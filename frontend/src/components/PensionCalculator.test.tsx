// @vitest-environment happy-dom
import { render } from "preact";
import { act } from "preact/test-utils";
import { describe, expect, it } from "vitest";
import { PensionCalculator } from "./PensionCalculator";
import { defaultInputs, scheme } from "../models/pension.gen";
import { formatNumber } from "../lib/format";

/** Let the generated model load and the calculator render. */
async function settle() {
  for (let i = 0; i < 5; i++) await act(async () => await new Promise((r) => setTimeout(r, 20)));
}

describe("the pension calculator", () => {
  it("shows the generated model's results and follows its inputs", async () => {
    const root = document.createElement("div");
    document.body.appendChild(root);
    render(<PensionCalculator scheme="grv" />, root);
    await settle();
    const text = () => root.textContent ?? "";
    expect(text()).toContain(`${formatNumber(scheme.grossMonthly(defaultInputs), 0)} €`);
    expect(text()).toContain(`${formatNumber(scheme.netMonthly(defaultInputs), 0)} €`);
    // Start at 70 instead: the result follows.
    const slider = root.querySelector<HTMLInputElement>("#calc-startAge")!;
    await act(() => {
      slider.value = "840";
      slider.dispatchEvent(new Event("input", { bubbles: true }));
    });
    await settle();
    expect(text()).toContain("Starting at 70 years");
    expect(text()).toContain(`${formatNumber(scheme.grossMonthly({ ...defaultInputs, startAge: 840 }), 0)} €`);
    // The steps of the computation, with their formulas.
    const how = [...root.querySelectorAll("button")].find((b) => b.textContent === "How this is computed")!;
    await act(() => how.click());
    expect(text()).toContain("Rentenzugangsfaktor");
    expect(text()).toContain("ep * zf * value");
    render(null, root);
  });

  it("says when there is no calculator for a scheme", async () => {
    const root = document.createElement("div");
    render(<PensionCalculator scheme="none" />, root);
    await settle();
    expect(root.textContent).toContain("No calculator for the scheme none.");
  });
});
