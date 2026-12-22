import GodsNumber.Main
import GodsNumber.Corner
/-! Sanity checks: the constants are the expected ones and the counting argument stops exactly where stated. -/
namespace Cube4
theorem obtm_nums : num obtm 1 = 9 ∧ num obtm 2 = 27 ∧ num obtm 3 = 27 := by decide +kernel
theorem sstm_nums : num sstm 1 = 12 ∧ num sstm 2 = 45 ∧ num sstm 3 = 6 := by decide +kernel
theorem btm_nums : num btm 1 = 18 ∧ num btm 2 = 43 ∧ num btm 3 = 2 := by decide +kernel
theorem obtm_stops : ¬ 24 ^ 6 * ballBound 9 27 27 35 < 3674160 * ((24).factorial / 2) ^ 2 := by decide +kernel
theorem sstm_stops : ¬ 24 ^ 6 * ballBound 12 45 6 32 < 3674160 * ((24).factorial / 2) ^ 2 := by decide +kernel
theorem btm_stops : ¬ 24 ^ 6 * ballBound 18 43 2 29 < 3674160 * ((24).factorial / 2) ^ 2 := by decide +kernel
theorem obtm_34 : ballBound 9 27 27 34 = 805833872313470991564376490258261198847636160 := by decide +kernel

/-! ## Per-corner counting checks: cornerNum values -/
theorem btm_cornerNum :
    cornerNum btm 0 1 = 9 ∧ cornerNum btm 0 2 = 6 ∧ cornerNum btm 0 3 = 0 ∧
    cornerNum btm 1 1 = 3 ∧ cornerNum btm 1 2 = 12 ∧ cornerNum btm 1 3 = 1 ∧
    cornerNum btm 2 1 = 3 ∧ cornerNum btm 2 2 = 13 ∧ cornerNum btm 2 3 = 0 ∧
    cornerNum btm 3 1 = 3 ∧ cornerNum btm 3 2 = 12 ∧ cornerNum btm 3 3 = 1 := by decide +kernel

theorem sstm_cornerNum :
    cornerNum sstm 0 1 = 6 ∧ cornerNum sstm 0 2 = 9 ∧ cornerNum sstm 0 3 = 0 ∧
    cornerNum sstm 1 1 = 2 ∧ cornerNum sstm 1 2 = 12 ∧ cornerNum sstm 1 3 = 2 ∧
    cornerNum sstm 2 1 = 2 ∧ cornerNum sstm 2 2 = 12 ∧ cornerNum sstm 2 3 = 2 ∧
    cornerNum sstm 3 1 = 2 ∧ cornerNum sstm 3 2 = 12 ∧ cornerNum sstm 3 3 = 2 := by decide +kernel

end Cube4
