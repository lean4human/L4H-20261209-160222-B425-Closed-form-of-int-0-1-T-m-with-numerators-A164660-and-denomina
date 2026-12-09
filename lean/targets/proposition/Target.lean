import Mathlib

-- Chebyshev polynomials as defined in the source (Section 1):
-- T_0 = 1, T_1 = x, T_{m+1} = 2 x T_m - T_{m-1}.
noncomputable def chebT : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => Polynomial.X
  | (m + 2) => 2 * Polynomial.X * chebT (m + 1) - chebT m

-- I_m = ∫_0^1 T_m(x) dx = ∑_{j=1}^{m+1} [x^{j-1}] T_m(x) / j  (source eq. (def)).
noncomputable def chebI (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 (m + 1), (chebT m).coeff (j - 1) / (j : ℚ)

-- a(m) = num(I_m) (A164660), d(m) = den(I_m) (A164661); reduced, positive denominator.
noncomputable def seqA (m : ℕ) : ℤ := (chebI m).num
noncomputable def seqD (m : ℕ) : ℕ := (chebI m).den

def wishpool_target_prop : Prop :=
  -- integral values
  (chebI 0 = 1 ∧ chebI 1 = 1 / 2 ∧
    ∀ m : ℕ, 2 ≤ m →
      (Even m → chebI m = -1 / ((m : ℚ) ^ 2 - 1)) ∧
      (m % 4 = 1 → chebI m = 1 / ((m : ℚ) + 1)) ∧
      (m % 4 = 3 → chebI m = -1 / ((m : ℚ) - 1))) ∧
  -- numerators
  (seqA 0 = 1 ∧
    ∀ m : ℕ, 1 ≤ m →
      (m % 4 = 1 → seqA m = 1) ∧ (m % 4 ≠ 1 → seqA m = -1)) ∧
  -- denominators
  (seqD 0 = 1 ∧
    ∀ m : ℕ,
      (2 ≤ m → Even m → (seqD m : ℤ) = (m : ℤ) ^ 2 - 1) ∧
      (m % 4 = 1 → (seqD m : ℤ) = (m : ℤ) + 1) ∧
      (m % 4 = 3 → (seqD m : ℤ) = (m : ℤ) - 1))
