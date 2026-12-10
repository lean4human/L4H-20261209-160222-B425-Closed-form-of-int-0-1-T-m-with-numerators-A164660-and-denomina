import Target

/-!
Closed form of `∫₀¹ Tₘ`.

The coefficient sum `chebI m` is the value at `T_m` of the ℚ-linear functional
`chebL p = ∑ₙ (n + 1)⁻¹ * coeff p n`, which satisfies `chebL p' = p(1) - p(0)`.
Mathlib's Chebyshev identities give `2 T_{k+2} = U_{k+2} - U_k` and
`T_{j+1}' = (j + 1) U_j`, so

  `2 I_{k+2} = (1 - T_{k+3}(0)) / (k + 3) - (1 - T_{k+1}(0)) / (k + 1)`.

The values `T_n(0)` cycle through `1, 0, -1, 0`, which gives the three branches.
Each value is `±1 / b` with `b > 0`, so its numerator is `±1` and its
denominator is `b`.
-/

open Polynomial Polynomial.Chebyshev

/-- `chebL p = ∑ₙ (n + 1)⁻¹ * coeff p n`, the integral of `p` over `[0, 1]`. -/
noncomputable def chebL : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun n => ((n : ℚ) + 1)⁻¹ • LinearMap.id

theorem chebL_apply (p : ℚ[X]) : chebL p = p.sum fun n a => ((n : ℚ) + 1)⁻¹ * a := by
  simp [chebL, Polynomial.lsum_apply]

theorem chebL_monomial (n : ℕ) (a : ℚ) : chebL (monomial n a) = ((n : ℚ) + 1)⁻¹ * a := by
  rw [chebL_apply, sum_monomial_index]
  simp

theorem chebL_derivative (p : ℚ[X]) : chebL (derivative p) = p.eval 1 - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, map_add, hp, hq, eval_add, eval_add]; ring
  | monomial n a =>
    rw [derivative_monomial, chebL_monomial]
    rcases n with _ | k
    · simp
    · simp
      field_simp

theorem chebT_eq : ∀ m : ℕ, chebT m = T ℚ (m : ℤ)
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | m + 2 => by
    rw [chebT, chebT_eq (m + 1), chebT_eq m,
      show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring, T_add_two]
    push_cast
    rfl

theorem natDegree_chebT (m : ℕ) : (chebT m).natDegree = m := by
  rw [chebT_eq, natDegree_T]
  simp

theorem cheb_sum_Icc_one (n : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ a ∈ Finset.range n, f (a + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem chebI_eq (m : ℕ) : chebI m = chebL (chebT m) := by
  rw [chebI, cheb_sum_Icc_one, chebL_apply,
    sum_over_range' _ (fun n => by simp) (m + 1) (by rw [natDegree_chebT]; omega)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [div_eq_inv_mul]

/-- `chebT0 n = T_n(0)`. -/
noncomputable def chebT0 (n : ℕ) : ℚ := (T ℚ (n : ℤ)).eval 0

theorem chebT0_add_two (n : ℕ) : chebT0 (n + 2) = -chebT0 n := by
  simp only [chebT0]
  push_cast
  rw [T_add_two]
  simp

theorem chebT0_odd (q : ℕ) : chebT0 (2 * q + 1) = 0 := by
  induction q with
  | zero => simp [chebT0]
  | succ q ih => rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 2 by ring, chebT0_add_two, ih, neg_zero]

theorem chebT0_four (q : ℕ) : chebT0 (4 * q) = 1 := by
  induction q with
  | zero => simp [chebT0]
  | succ q ih => rw [show 4 * (q + 1) = 4 * q + 2 + 2 by ring, chebT0_add_two, chebT0_add_two, ih, neg_neg]

theorem chebT0_four_two (q : ℕ) : chebT0 (4 * q + 2) = -1 := by
  rw [chebT0_add_two, chebT0_four]

/-- `(j + 1) ∫₀¹ U_j = T_{j+1}(1) - T_{j+1}(0)`. -/
theorem chebL_U (j : ℕ) : ((j : ℚ) + 1) * chebL (U ℚ (j : ℤ)) = 1 - chebT0 (j + 1) := by
  have h := chebL_derivative (T ℚ ((j : ℤ) + 1))
  rw [T_derivative_eq_U, T_eval_one, add_sub_cancel_right] at h
  have hc : (((j : ℤ) + 1 : ℤ) : ℚ[X]) = C ((j : ℚ) + 1) := by simp
  rw [hc, ← smul_eq_C_mul, map_smul, smul_eq_mul] at h
  rw [h, chebT0]
  push_cast
  rfl

theorem cheb_two_T (k : ℤ) : (2 : ℚ[X]) * T ℚ (k + 2) = U ℚ (k + 2) - U ℚ k := by
  have h1 := T_eq_U_sub_X_mul_U ℚ (k + 2)
  have h2 := U_add_two ℚ k
  rw [show k + 2 - 1 = k + 1 by ring] at h1
  linear_combination 2 * h1 + h2

theorem chebI_master (k : ℕ) :
    chebI (k + 2) = ((1 - chebT0 (k + 3)) / ((k : ℚ) + 3) - (1 - chebT0 (k + 1)) / ((k : ℚ) + 1)) / 2 := by
  have hA : ((k : ℚ) + 3) * chebL (U ℚ ((k : ℤ) + 2)) = 1 - chebT0 (k + 3) := by
    have h := chebL_U (k + 2)
    rw [show k + 2 + 1 = k + 3 from rfl] at h
    push_cast at h
    linear_combination h
  have hB := chebL_U k
  have hT := congrArg chebL (cheb_two_T (k : ℤ))
  rw [two_mul, map_add, map_sub] at hT
  have hA' : chebL (U ℚ ((k : ℤ) + 2)) = (1 - chebT0 (k + 3)) / ((k : ℚ) + 3) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hA
  have hB' : chebL (U ℚ (k : ℤ)) = (1 - chebT0 (k + 1)) / ((k : ℚ) + 1) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hB
  rw [chebI_eq, chebT_eq, ← hA', ← hB']
  push_cast
  linear_combination hT / 2

theorem chebI_zero : chebI 0 = 1 := by
  rw [chebI_eq, show chebT 0 = monomial 0 1 by simp [chebT], chebL_monomial]
  norm_num

theorem chebI_one : chebI 1 = 1 / 2 := by
  rw [chebI_eq, show chebT 1 = monomial 1 1 by simp [chebT, monomial_one_one_eq_X], chebL_monomial]
  norm_num

theorem chebI_even (q : ℕ) : chebI (2 * q + 2) = -1 / (((2 * q + 2 : ℕ) : ℚ) ^ 2 - 1) := by
  rw [chebI_master, show 2 * q + 3 = 2 * (q + 1) + 1 by ring, chebT0_odd, chebT0_odd]
  push_cast
  rw [show (2 * (q : ℚ) + 2) ^ 2 - 1 = (2 * q + 3) * (2 * q + 1) by ring]
  field_simp
  ring

theorem chebI_one_mod_four (q : ℕ) : chebI (4 * q + 1) = 1 / (((4 * q + 1 : ℕ) : ℚ) + 1) := by
  rcases q with _ | q
  · norm_num [chebI_one]
  · rw [show 4 * (q + 1) + 1 = 4 * q + 3 + 2 by ring, chebI_master,
      show 4 * q + 3 + 3 = 4 * (q + 1) + 2 by ring, chebT0_four_two,
      show 4 * q + 3 + 1 = 4 * (q + 1) by ring, chebT0_four]
    push_cast
    field_simp
    ring

theorem chebI_three_mod_four (q : ℕ) : chebI (4 * q + 3) = -1 / (((4 * q + 3 : ℕ) : ℚ) - 1) := by
  rw [show 4 * q + 3 = 4 * q + 1 + 2 by ring, chebI_master,
    show 4 * q + 1 + 3 = 4 * (q + 1) by ring, chebT0_four,
    show 4 * q + 1 + 1 = 4 * q + 2 by ring, chebT0_four_two]
  push_cast
  rw [show (4 * (q : ℚ) + 1 + 2 - 1) = 4 * q + 2 by ring]
  field_simp
  ring

theorem cheb_num_den {x : ℚ} {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : 0 < b) (hx : x = a / b) :
    x.num = a ∧ (x.den : ℤ) = b := by
  subst hx
  have hc : Nat.Coprime a.natAbs b.natAbs := by rcases ha with rfl | rfl <;> simp
  exact ⟨Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc⟩

theorem cheb_nd_even (q : ℕ) :
    seqA (2 * q + 2) = -1 ∧ (seqD (2 * q + 2) : ℤ) = ((2 * q + 2 : ℕ) : ℤ) ^ 2 - 1 :=
  cheb_num_den (Or.inr rfl) (by push_cast; nlinarith [(Nat.cast_nonneg q : (0 : ℤ) ≤ q)])
    (by rw [chebI_even]; push_cast; try ring)

theorem cheb_nd_one (q : ℕ) :
    seqA (4 * q + 1) = 1 ∧ (seqD (4 * q + 1) : ℤ) = ((4 * q + 1 : ℕ) : ℤ) + 1 :=
  cheb_num_den (Or.inl rfl) (by omega) (by rw [chebI_one_mod_four]; push_cast; try ring)

theorem cheb_nd_three (q : ℕ) :
    seqA (4 * q + 3) = -1 ∧ (seqD (4 * q + 3) : ℤ) = ((4 * q + 3 : ℕ) : ℤ) - 1 :=
  cheb_num_den (Or.inr rfl) (by omega) (by rw [chebI_three_mod_four]; push_cast; try ring)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨chebI_zero, chebI_one, fun m hm => ⟨fun he => ?_, fun h1 => ?_, fun h3 => ?_⟩⟩,
    ⟨?_, fun m hm => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩,
    ⟨?_, fun m => ⟨fun hm he => ?_, fun h1 => ?_, fun h3 => ?_⟩⟩⟩
  · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 2 := by
      obtain ⟨r, hr⟩ := he
      exact ⟨r - 1, by omega⟩
    exact chebI_even q
  · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
    exact chebI_one_mod_four q
  · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
    exact chebI_three_mod_four q
  · simp [seqA, chebI_zero]
  · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
    exact (cheb_nd_one q).1
  · rcases Nat.even_or_odd m with he | ho
    · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 2 := by
        obtain ⟨r, hr⟩ := he
        exact ⟨r - 1, by omega⟩
      exact (cheb_nd_even q).1
    · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 3 := by
        obtain ⟨r, hr⟩ := ho
        exact ⟨m / 4, by omega⟩
      exact (cheb_nd_three q).1
  · simp [seqD, chebI_zero]
  · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 2 := by
      obtain ⟨r, hr⟩ := he
      exact ⟨r - 1, by omega⟩
    exact (cheb_nd_even q).2
  · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
    exact (cheb_nd_one q).2
  · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
    exact (cheb_nd_three q).2
