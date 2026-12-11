import Mathlib

open scoped ENNReal

def wishpool_target_prop : Prop :=
  ∀ (G : ℝ), 0 < G →
    let noJumpEntry (ρ : ℤ × ℤ → ℂ) (x y : ℤ) : ℂ :=
      let left := ρ (x - 1, y) + ρ (x + 1, y)
      let right := ρ (x, y - 1) + ρ (x, y + 1)
      Complex.I * (left - right) + (G : ℂ) * (left + right - 4 * ρ (x, y))
    let jumpWeight (ρ : ℤ × ℤ → ℂ) (k : ℤ) : ℂ :=
      ρ (k, k) - ρ (k, k + 1) - ρ (k + 1, k) + ρ (k + 1, k + 1)
    let jumpEntry (ρ : ℤ × ℤ → ℂ) (x y : ℤ) : ℂ :=
      (if y = x ∨ y = x + 1 then jumpWeight ρ x else 0) +
        (if y = x - 1 ∨ y = x then jumpWeight ρ (x - 1) else 0)
    ∃ full noJump : lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2,
      (∀ ρ (x y : ℤ), noJump ρ (x, y) = noJumpEntry ρ x y) ∧
      (∀ ρ (x y : ℤ), full ρ (x, y) = noJumpEntry ρ x y + (G : ℂ) * jumpEntry ρ x y) ∧
      spectrum ℂ full = spectrum ℂ noJump ∧
      spectrum ℂ noJump = convexHull ℝ ({-8 * (G : ℂ), -4 * Complex.I, 0, 4 * Complex.I} : Set ℂ)
