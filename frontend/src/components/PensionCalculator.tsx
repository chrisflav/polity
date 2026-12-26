import { useEffect, useMemo, useState } from "preact/hooks";
import { formatNumber } from "../lib/format";
import { LineChart, type Line } from "./LineChart";
import { Figure as Stat } from "./Panels";

/**
 * The interactive pension calculator. Every number it shows comes from a scheme's generated model
 * (`src/models/*.gen.ts`, written by `lake exe polity gen-ts` from the Lean model): the component
 * only sets inputs, calls the scheme's functions and lays out what they return. A second scheme is
 * a second generated module with the same exports.
 */

type Value = number | boolean;
type Inputs = Record<string, Value>;
type Fn<T> = (inp: never, trace?: TraceStep[]) => T;

interface TraceStep {
  fn: string;
  name: string;
  value: number;
}

interface InputInfo {
  readonly name: string;
  readonly type: string;
  readonly label: string;
  readonly description: string;
  readonly unit: string;
  readonly min: number;
  readonly max: number;
  readonly step: number;
  readonly options: readonly { readonly value: number; readonly label: string }[];
}

/** What every generated scheme module exports. */
export interface SchemeModule {
  defaultInputs: object;
  inputInfo: readonly InputInfo[];
  stepInfo: readonly { fn: string; name: string; description: string; unit: string; formula: string }[];
  paramInfo: readonly { name: string; value: number; unit: string; description: string; source: string; url: string }[];
  tableInfo: readonly { name: string; keys: readonly string[]; description: string; source: string; url: string }[];
  functionInfo: readonly { name: string; doc: string; source: string }[];
  scheme: {
    id: string;
    name: string;
    earliestStart: Fn<number>;
    startAllowed: Fn<boolean>;
    grossMonthly: Fn<number>;
    netMonthly: Fn<number>;
    expectedYears: Fn<number>;
    expectedLifetime: Fn<number>;
    expectedLifetimeNet: Fn<number>;
    pensionWealth: Fn<number>;
    returnEmployee: Fn<number>;
    returnFull: Fn<number>;
    returnEmployeeNet: Fn<number>;
    returnFullNet: Fn<number>;
    breakEvenEmployee: Fn<number>;
    breakEvenFull: Fn<number>;
  };
}

/** The generated modules by scheme id, loaded when a calculator is shown. */
const loaders: Record<string, () => Promise<SchemeModule>> = {
  grv: () => import("../models/pension.gen") as Promise<SchemeModule>,
};

/** The groups the controls are shown in; an input not named here goes to the last. */
const groups: { title: string; inputs: string[] }[] = [
  { title: "You", inputs: ["birthYear", "female", "startAge"] },
  { title: "Working life", inputs: ["earnings", "careerStart", "contributionYears"] },
  { title: "Children", inputs: ["childrenBefore1992", "childrenSince1992", "childCredit"] },
  { title: "Spouse", inputs: ["married", "spouseBirthYear", "spouseFemale", "spousePension"] },
  { title: "Health insurance and tax", inputs: ["insurance", "topUp", "privatePremium", "churchTax", "churchRate"] },
  { title: "Assumptions", inputs: ["indexation", "inflation", "discount"] },
];

/** Inputs shown only when another input makes them matter. */
function relevant(name: string, inp: Inputs): boolean {
  if (["spouseBirthYear", "spouseFemale", "spousePension"].includes(name)) return inp.married === true;
  if (name === "topUp") return inp.insurance !== 2;
  if (name === "privatePremium") return inp.insurance === 2;
  if (name === "churchRate") return inp.churchTax === true;
  return true;
}

/** An age in months as years and months: `63 years 7 months`. */
export function ageText(months: number): string {
  const y = Math.floor(months / 12);
  const m = Math.round(months - 12 * y);
  return m === 0 ? `${y} years` : `${y} years ${m} month${m === 1 ? "" : "s"}`;
}

const euros = (v: number) => (Number.isFinite(v) ? `${formatNumber(v, 0)} €` : "–");
const percent = (v: number) => (Number.isFinite(v) ? `${formatNumber(v, 2)} %` : "none");
const age = (v: number) => (Number.isFinite(v) ? `${formatNumber(v, 0)}` : "after 101");

function Control({
  info,
  value,
  min,
  onChange,
}: {
  info: InputInfo;
  value: Value;
  min: number;
  onChange: (v: Value) => void;
}) {
  const id = `calc-${info.name}`;
  if (info.type === "bool")
    return (
      <label class="calc-check" title={info.description || undefined}>
        <input type="checkbox" checked={value === true} onChange={(e) => onChange(e.currentTarget.checked)} />{" "}
        {info.label}
      </label>
    );
  if (info.options.length > 0)
    return (
      <label class="calc-field" for={id} title={info.description || undefined}>
        <span>{info.label}</span>
        <select id={id} value={String(value)} onChange={(e) => onChange(Number(e.currentTarget.value))}>
          {info.options.map((o) => (
            <option key={o.value} value={String(o.value)}>
              {o.label}
            </option>
          ))}
        </select>
      </label>
    );
  const v = Number(value);
  const shown = info.name === "startAge" ? ageText(v) : `${formatNumber(v, info.step < 1 ? (info.step < 0.1 ? 2 : 1) : 0)}${info.unit && info.unit !== "months" ? ` ${info.unit}` : ""}`;
  const set = (x: number) => {
    if (Number.isFinite(x)) onChange(Math.min(info.max, Math.max(min, x)));
  };
  return (
    <label class="calc-field" for={id} title={info.description || undefined}>
      <span>
        {info.label}: <strong>{shown}</strong>
      </span>
      <span class="calc-slider">
        <input
          id={id}
          type="range"
          min={min}
          max={info.max}
          step={info.step}
          value={v}
          onInput={(e) => set(Number(e.currentTarget.value))}
        />
        <input
          type="number"
          aria-label={info.label}
          min={min}
          max={info.max}
          step={info.step}
          value={v}
          onChange={(e) => set(Number(e.currentTarget.value))}
        />
      </span>
    </label>
  );
}

/** The calculator's results for one start age. */
interface Point {
  months: number;
  allowed: boolean;
  gross: number;
  net: number;
  years: number;
  lifetime: number;
  lifetimeNet: number;
  wealth: number;
  irrEmployee: number;
  irrFull: number;
  irrEmployeeNet: number;
  irrFullNet: number;
  breakEvenEmployee: number;
  breakEvenFull: number;
}

function evaluate(m: SchemeModule, inp: Inputs, trace?: TraceStep[]): Point {
  const s = m.scheme;
  const i = inp as never;
  return {
    months: Number(inp.startAge),
    allowed: s.startAllowed(i, trace),
    gross: s.grossMonthly(i, trace),
    net: s.netMonthly(i, trace),
    years: s.expectedYears(i, trace),
    lifetime: s.expectedLifetime(i, trace),
    lifetimeNet: s.expectedLifetimeNet(i, trace),
    wealth: s.pensionWealth(i, trace),
    irrEmployee: s.returnEmployee(i, trace),
    irrFull: s.returnFull(i, trace),
    irrEmployeeNet: s.returnEmployeeNet(i, trace),
    irrFullNet: s.returnFullNet(i, trace),
    breakEvenEmployee: s.breakEvenEmployee(i, trace),
    breakEvenFull: s.breakEvenFull(i, trace),
  };
}

function lineOf(id: string, name: string, color: string, points: Point[], f: (p: Point) => number): Line {
  return {
    id,
    name,
    kind: "data",
    color,
    points: points
      .filter((p) => Number.isFinite(f(p)))
      .map((p) => ({ t: p.months / 12, v: f(p), period: ageText(p.months) })),
  };
}

function Legend({ lines }: { lines: Line[] }) {
  return (
    <ul class="legend" aria-label="Legend">
      {lines.map((l) => (
        <li key={l.id}>
          <i class="swatch swatch-block" style={{ background: `var(${l.color})` }} /> {l.name}
        </li>
      ))}
    </ul>
  );
}

/** The steps of the computation for the current inputs, with their formulas and values. */
function HowComputed({ m, inp }: { m: SchemeModule; inp: Inputs }) {
  const [open, setOpen] = useState(false);
  const steps = useMemo(() => {
    if (!open) return [];
    const trace: TraceStep[] = [];
    evaluate(m, inp, trace);
    const seen = new Set<string>();
    return trace.flatMap((t) => {
      const key = `${t.fn}.${t.name}`;
      if (seen.has(key)) return [];
      seen.add(key);
      const d = m.stepInfo.find((s) => s.fn === t.fn && s.name === t.name);
      return d ? [{ ...d, value: t.value }] : [];
    });
  }, [m, inp, open]);
  return (
    <div class="calc-how">
      <button class="link-button" onClick={() => setOpen(!open)} aria-expanded={open}>
        {open ? "Hide how this is computed" : "How this is computed"}
      </button>
      {open && (
        <>
          <p class="source">
            Each step as the model names it, in the order it is computed for the inputs above. The functions are
            generated from the Lean model; the formulas are written in its model language.
          </p>
          <div class="table-wrap">
            <table>
              <thead>
                <tr>
                  <th scope="col">Step</th>
                  <th scope="col" class="num">
                    Value
                  </th>
                  <th scope="col">Formula</th>
                </tr>
              </thead>
              <tbody>
                {steps.map((s) => (
                  <tr key={`${s.fn}.${s.name}`}>
                    <th scope="row">
                      {s.description} <span class="muted">({s.fn})</span>
                    </th>
                    <td class="num">
                      {formatNumber(s.value, Math.abs(s.value) < 10 ? 4 : 2)}
                      {s.unit && s.unit !== "%" ? ` ${s.unit}` : s.unit}
                    </td>
                    <td>
                      <code>{s.formula}</code>
                    </td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
          <h4>Rules and tables</h4>
          <ul class="calc-sources">
            {m.paramInfo.map((p) => (
              <li key={p.name}>
                {p.description}: <strong>{formatNumber(p.value, p.value % 1 === 0 ? 0 : 4)}</strong>
                {p.unit} (<code>{p.name}</code>), <a href={p.url}>{p.source}</a>
              </li>
            ))}
            {m.tableInfo.map((t) => (
              <li key={t.name}>
                {t.description} (<code>{t.name}</code>, by {t.keys.join(" and ")}), <a href={t.url}>{t.source}</a>
              </li>
            ))}
          </ul>
        </>
      )}
    </div>
  );
}

function Calculator({ m }: { m: SchemeModule }) {
  const [inp, setInp] = useState<Inputs>(() => ({ ...(m.defaultInputs as Inputs) }));
  const earliest = m.scheme.earliestStart(inp as never);
  const set = (name: string, v: Value) => setInp((cur) => ({ ...cur, [name]: v }));
  // Keep the start within what the law allows.
  useEffect(() => {
    if (Number(inp.startAge) < earliest) set("startAge", earliest);
  }, [earliest]);
  const current = useMemo(() => evaluate(m, inp), [m, inp]);
  const curve = useMemo(() => {
    const info = m.inputInfo.find((i) => i.name === "startAge");
    const last = info?.max ?? 840;
    const months: number[] = [];
    for (let a = earliest; a <= last; a += 6) months.push(a);
    if (months[months.length - 1] !== last) months.push(last);
    return months.map((mo) => evaluate(m, { ...inp, startAge: mo }));
  }, [m, inp, earliest]);
  const irrLines = [
    lineOf("e", "Employee's half, gross", "--cat-1", curve, (p) => p.irrEmployee),
    lineOf("en", "Employee's half, after tax", "--cat-2", curve, (p) => p.irrEmployeeNet),
    lineOf("f", "Whole contribution, gross", "--cat-3", curve, (p) => p.irrFull),
    lineOf("fn", "Whole contribution, after tax", "--cat-4", curve, (p) => p.irrFullNet),
  ];
  const sumLines = [
    lineOf("g", "Expected pensions, gross", "--cat-1", curve, (p) => p.lifetime / 1000),
    lineOf("n", "Expected pensions, net", "--cat-2", curve, (p) => p.lifetimeNet / 1000),
    lineOf("w", "Value today, gross", "--cat-3", curve, (p) => p.wealth / 1000),
  ];
  const grouped = groups.map((g) => ({
    ...g,
    infos: g.inputs.flatMap((n) => m.inputInfo.filter((i) => i.name === n)),
  }));
  const named = new Set(groups.flatMap((g) => g.inputs));
  const rest = m.inputInfo.filter((i) => !named.has(i.name));
  if (rest.length > 0) grouped[grouped.length - 1].infos.push(...rest);
  return (
    <div class="calc">
      <form class="calc-controls" onSubmit={(e) => e.preventDefault()} aria-label="Inputs">
        {grouped.map((g) => (
          <fieldset key={g.title}>
            <legend>{g.title}</legend>
            {g.infos
              .filter((i) => relevant(i.name, inp))
              .map((i) => (
                <Control
                  key={i.name}
                  info={i}
                  value={inp[i.name]}
                  min={i.name === "startAge" ? earliest : i.min}
                  onChange={(v) => set(i.name, v)}
                />
              ))}
          </fieldset>
        ))}
        <button type="button" class="link-button" onClick={() => setInp({ ...(m.defaultInputs as Inputs) })}>
          Reset to the defaults
        </button>
      </form>
      <div class="calc-results">
        {!current.allowed && (
          <p class="status status-error">
            The pension cannot start at {ageText(current.months)}: it needs 35 years of contributions to start before
            the Regelaltersgrenze, and cannot start before {ageText(earliest)}.
          </p>
        )}
        <h4>Starting at {ageText(current.months)}</h4>
        <dl class="figures">
          <Stat label="Gross pension a month">{euros(current.gross)}</Stat>
          <Stat label="Net, after health insurance and tax">{euros(current.net)}</Stat>
          <Stat label="Expected years of pension">{formatNumber(current.years, 1)}</Stat>
          <Stat label="Expected pensions, gross">{euros(current.lifetime)}</Stat>
          <Stat label="Expected pensions, net">{euros(current.lifetimeNet)}</Stat>
          <Stat label="Value today, gross">{euros(current.wealth)}</Stat>
        </dl>
        <h4>Return on the contributions, real, a year</h4>
        <dl class="figures">
          <Stat label="Employee's half, gross">{percent(current.irrEmployee)}</Stat>
          <Stat label="Employee's half, after tax">{percent(current.irrEmployeeNet)}</Stat>
          <Stat label="Whole contribution, gross">{percent(current.irrFull)}</Stat>
          <Stat label="Whole contribution, after tax">{percent(current.irrFullNet)}</Stat>
          <Stat label="Pensions reach the employee's half by age">{age(current.breakEvenEmployee)}</Stat>
          <Stat label="Pensions reach the whole contribution by age">{age(current.breakEvenFull)}</Stat>
        </dl>
        <p class="source">
          In euros of 2026. Expected values for someone of this birth year and sex alive today, from the Destatis
          cohort life tables; the value today is discounted at the real rate set below the assumptions. The break-even
          ages hold for someone who lives that long, undiscounted.
        </p>
        <h4>By the age the pension starts</h4>
        <div class="calc-charts">
          <div>
            <Legend lines={irrLines} />
            <LineChart lines={irrLines} decimals={2} unit="% a year, real" height={240} label="Internal rate of return by start age" />
          </div>
          <div>
            <Legend lines={sumLines} />
            <LineChart lines={sumLines} decimals={0} unit="thousand € of 2026" height={240} label="Expected pensions by start age" />
          </div>
        </div>
        <p class="source">Horizontal axis: age the pension starts, in years.</p>
        <HowComputed m={m} inp={inp} />
      </div>
    </div>
  );
}

/** The calculator of a scheme, by its id: `grv` for the statutory pension. */
export function PensionCalculator({ scheme }: { scheme: string }) {
  const [m, setM] = useState<SchemeModule | null>(null);
  const [error, setError] = useState<string | null>(null);
  useEffect(() => {
    const load = loaders[scheme];
    if (!load) {
      setError(`No calculator for the scheme ${scheme}.`);
      return;
    }
    load().then(setM, (e) => setError(String(e)));
  }, [scheme]);
  if (error) return <p class="status status-error">{error}</p>;
  if (!m) return <p class="status">Loading the calculator…</p>;
  return <Calculator m={m} />;
}
