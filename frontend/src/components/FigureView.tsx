import type { CrisisDecade, CrisisEpisode, CrisisYear, Figure, Reform } from "../api/client";
import { crisisDomains } from "../lib/format";
import { formatNumber } from "../lib/format";
import { BarChart, type Bar } from "./BarChart";
import { CrisisTimeline } from "./CrisisTimeline";
import { DecadeBars } from "./DecadeBars";
import { ReformRail } from "./ReformRail";
import { Figure as StatFigure } from "./Panels";
import { lineColor, LineChart } from "./LineChart";
import { PensionCalculator } from "./PensionCalculator";
import { ScatterChart } from "./ScatterChart";

/** The swatches of a figure's lines or segments, when there is more than one. */
function FigureLegend({ figure }: { figure: Figure }) {
  const items =
    figure.kind === "line"
      ? figure.lines.map((l) => ({ name: l.name, color: lineColor({ kind: l.kind, color: l.color ?? undefined }) }))
      : figure.segments.map((s) => ({ name: s.name, color: `var(${s.color})` }));
  if (items.length < 2 && !(figure.kind === "line" && figure.band)) return null;
  return (
    <ul class="legend" aria-label="Legend">
      {items.map((i) => (
        <li key={i.name}>
          <i class="swatch swatch-block" style={{ background: i.color }} /> {i.name}
        </li>
      ))}
      {figure.kind === "line" && figure.band && (
        <li>
          <i class="swatch swatch-band" /> {figure.band.name}
        </li>
      )}
    </ul>
  );
}

function bars(figure: Figure): Bar[] {
  const segmentColor = (i: number) =>
    figure.rows.every((r) => r.values.length > 1) ? figure.segments[i]?.color : undefined;
  return figure.rows.map((r) => ({
    id: r.id,
    label: r.label,
    emphasis: r.emphasis,
    note:
      r.note ??
      formatNumber(
        r.values.reduce((a, b) => a + b, 0),
        figure.decimals,
      ),
    segments: r.values.map((value, i) => ({ value, color: r.color ?? segmentColor(i) })),
    detail:
      r.values.length > 1
        ? r.values.map((v, i) => `${figure.segments[i]?.name ?? ""}: ${formatNumber(v, figure.decimals)}`)
        : undefined,
  }));
}

/** A chart of its own kind: the component named by the figure, given the figure's payload. */
function Custom({ figure }: { figure: Figure }) {
  const domainLegend = (
    <ul class="legend" aria-label="Legend">
      {crisisDomains.map((d) => (
        <li key={d.domain}>
          <i class="swatch swatch-block" style={{ background: `var(${d.color})` }} /> {d.name}
        </li>
      ))}
    </ul>
  );
  switch (figure.component) {
    case "decades":
      return (
        <>
          {domainLegend}
          <DecadeBars decades={figure.payload as CrisisDecade[]} />
        </>
      );
    case "crisisTimeline": {
      const p = figure.payload as {
        episodes: CrisisEpisode[];
        years: CrisisYear[];
        country: string;
        from: number;
        to: number;
      };
      return <CrisisTimeline {...p} />;
    }
    case "pensionCalculator":
      return <PensionCalculator scheme={(figure.payload as { scheme: string }).scheme} />;
    case "reformRail":
      return <ReformRail reforms={figure.payload as Reform[]} from={1950} to={new Date().getFullYear() + 2} />;
    default:
      return <p class="status status-error">No chart of the kind {figure.component}.</p>;
  }
}

/** A figure as a chart or a table, with its statistics above it. */
export function FigureView({ figure }: { figure: Figure }) {
  return (
    <>
      {figure.stats.length > 0 && (
        <dl class="figures">
          {figure.stats.map((st) => (
            <StatFigure key={st.label} label={st.label}>
              {formatNumber(st.value, st.decimals)}
              {st.unit}
            </StatFigure>
          ))}
        </dl>
      )}
      <Chart figure={figure} />
    </>
  );
}

function Chart({ figure }: { figure: Figure }) {
  switch (figure.kind) {
    case "line":
      return (
        <>
          <FigureLegend figure={figure} />
          <LineChart
            lines={figure.lines.map((l) => ({ ...l, color: l.color ?? undefined }))}
            band={figure.band ?? undefined}
            markers={figure.markers}
            spans={figure.spans}
            decimals={figure.decimals}
            unit={figure.yUnit}
            xDomain={figure.xDomain ?? undefined}
            label={figure.title}
          />
          {figure.xUnit && <p class="source">Horizontal axis: {figure.xUnit}.</p>}
        </>
      );
    case "bars":
      return (
        <>
          <FigureLegend figure={figure} />
          <BarChart
            bars={bars(figure)}
            unit={figure.xUnit}
            decimals={figure.decimals}
            max={figure.max ?? undefined}
            reference={figure.xReference}
            label={figure.title}
          />
        </>
      );
    case "scatter":
      return (
        <ScatterChart
          points={figure.points}
          xUnit={figure.xUnit}
          yUnit={figure.yUnit}
          decimals={figure.decimals}
          xReference={figure.xReference}
          yReference={figure.yReference}
          frontier={figure.frontier}
          fit={figure.lines[0]?.points.map((p) => ({ x: p.t, y: p.v }))}
          label={figure.title}
        />
      );
    case "custom":
      return <Custom figure={figure} />;
    case "table":
      return (
        <div class="table-wrap">
          <table>
            <thead>
              <tr>
                {figure.columns.map((c, i) => (
                  <th
                    key={i}
                    scope="col"
                    class={i > 0 && figure.cells.every((r) => r[i]?.value != null) ? "num" : undefined}
                  >
                    {c}
                  </th>
                ))}
              </tr>
            </thead>
            <tbody>
              {figure.cells.map((row, i) => (
                <tr key={i}>
                  {row.map((c, j) =>
                    j === 0 ? (
                      <th key={j} scope="row">
                        {c.href ? <a href={c.href}>{c.text}</a> : c.text}
                      </th>
                    ) : (
                      <td key={j} class={c.value != null ? "num" : undefined}>
                        {c.href ? <a href={c.href}>{c.text}</a> : c.text}
                      </td>
                    ),
                  )}
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      );
  }
}

/** The numbers of a figure as rows of a table: the inspector shows them and offers them as CSV. */
export function figureData(figure: Figure): { columns: string[]; rows: (string | number | null)[][] } {
  switch (figure.kind) {
    case "line": {
      const periods: { period: string; t: number }[] = [];
      for (const l of figure.lines)
        for (const p of l.points) if (!periods.some((q) => q.period === p.period)) periods.push(p);
      periods.sort((a, b) => a.t - b.t);
      const band = figure.band;
      return {
        columns: [
          "Period",
          ...figure.lines.map((l) => l.name),
          ...(band ? [`${band.name}, low`, `${band.name}, high`] : []),
        ],
        rows: periods.map(({ period, t }) => [
          period,
          ...figure.lines.map((l) => l.points.find((p) => p.period === period)?.v ?? null),
          ...(band
            ? (() => {
                const b = band.points.find((q) => Math.abs(q.t - t) < 1e-6);
                return [b?.lo ?? null, b?.hi ?? null];
              })()
            : []),
        ]),
      };
    }
    case "bars": {
      const stacked = figure.rows.some((r) => r.values.length > 1);
      return {
        columns: ["", ...(stacked ? figure.segments.map((s) => s.name) : [figure.xUnit || "Value"])],
        rows: figure.rows.map((r) => [r.label, ...r.values]),
      };
    }
    case "scatter":
      return {
        columns: ["", figure.xUnit, figure.yUnit, "On the frontier"],
        rows: figure.points.map((p) => [p.name, p.x, p.y, figure.frontier.includes(p.id) ? "yes" : ""]),
      };
    case "custom":
    case "table":
      return {
        columns: figure.columns,
        rows: figure.cells.map((r) => r.map((c) => c.value ?? c.text)),
      };
  }
}

/** Rows as comma-separated values, with full precision. */
export function toCsv(columns: string[], rows: (string | number | null)[][]): string {
  const cell = (c: string | number | null) => {
    if (c === null) return "";
    const s = String(c);
    return /[",\n]/.test(s) ? `"${s.replaceAll('"', '""')}"` : s;
  };
  return [columns, ...rows].map((r) => r.map(cell).join(",")).join("\n");
}
