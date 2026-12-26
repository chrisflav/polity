import { describe, expect, it } from "vitest";
import golden from "./pension.golden.json";
import { defaultInputs, scheme, stepInfo, type Inputs, type TraceStep } from "./pension.gen";

/**
 * The generated TypeScript must give the numbers the Lean evaluator gives: the golden cases are
 * written by `lake exe polity gen-ts` from Lean. Both compute in IEEE doubles with the same
 * operations; only `Math.pow` may differ from Lean's `pow` in the last place, so the results are
 * compared to a relative tolerance of 1e-9.
 */
type Role = Exclude<keyof typeof scheme, "id" | "name">;

function close(got: number | boolean, want: number | boolean | null): boolean {
  if (typeof want === "boolean" || typeof got === "boolean") return got === want;
  if (want === null) return Number.isNaN(got);
  return Math.abs(got - want) <= 1e-9 * Math.max(1, Math.abs(want));
}

describe("the generated pension model", () => {
  for (const c of golden.cases) {
    it(`gives Lean's results: ${c.name}`, () => {
      const inp = { ...defaultInputs, ...c.inputs } as Inputs;
      for (const [role, want] of Object.entries(c.results)) {
        const got = scheme[role as Role](inp);
        expect(close(got, want as number | boolean | null), `${role}: ${got} vs ${want}`).toBe(true);
      }
    });
  }

  it("records only steps it declares", () => {
    const trace: TraceStep[] = [];
    scheme.returnFullNet(defaultInputs, trace);
    expect(trace.length).toBeGreaterThan(0);
    for (const s of trace) expect(stepInfo.some((d) => d.fn === s.fn && d.name === s.name)).toBe(true);
  });
});
