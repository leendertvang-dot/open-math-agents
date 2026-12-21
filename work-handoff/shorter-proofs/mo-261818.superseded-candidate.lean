import OMAStatements.S_mo_261818

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_261818.main := by
  intro x hx
  set φ : ℝ := (1 + Real.sqrt 5) / 2 with hφ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ1 : 1 < φ := by rw [hφ]; nlinarith [Real.sqrt_nonneg 5]
  have hφpos : 0 < φ := by linarith
  have hφeq : 1 + 1 / φ = φ := by
    field_simp
    rw [hφ]; nlinarith
  set f : ℝ → ℝ := fun y => 1 + 1 / y
  set a : ℕ → ℝ := fun n => f^[n] x with ha
  have hstep : ∀ n, a (n + 1) = 1 + 1 / a n := by
    intro n; simp only [ha]; rw [Function.iterate_succ_apply']
  have hpos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => simpa [ha] using hx
    | succ n ih => rw [hstep]; positivity
  have hge1 : ∀ n, 1 ≤ a (n + 1) := by
    intro n; rw [hstep]; have := hpos n; have : 0 < 1 / a n := by positivity
    linarith
  have hcontr : ∀ n, |a (n + 2) - φ| ≤ |a (n + 1) - φ| / φ := by
    intro n
    have hy := hge1 n
    have hyp : 0 < a (n + 1) := hpos (n + 1)
    rw [hstep (n + 1)]
    have : 1 + 1 / a (n + 1) - φ = (φ - a (n + 1)) / (a (n + 1) * φ) := by
      have e1 : 1 + 1 / a (n + 1) - φ = 1 / a (n + 1) - 1 / φ := by linarith
      rw [e1]
      field_simp
    rw [this, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < a (n + 1) * φ)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hφpos (le_mul_of_one_le_left hφpos.le hy)
  have hbound : ∀ n, |a (n + 1) - φ| ≤ |a 1 - φ| * (1 / φ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc |a (n + 1 + 1) - φ| ≤ |a (n + 1) - φ| / φ := hcontr n
        _ ≤ (|a 1 - φ| * (1 / φ) ^ n) / φ := by gcongr
        _ = |a 1 - φ| * (1 / φ) ^ (n + 1) := by rw [pow_succ]; ring
  refine (tendsto_add_atTop_iff_nat 1).mp (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) hbound ?_))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hφpos).2 hφ1)).const_mul (|a 1 - φ|)
