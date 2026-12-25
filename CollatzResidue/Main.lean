/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import CollatzResidue.Lemma
public import CollatzResidue.Table

@[expose] public section

open Finset

namespace CollatzResidue

/-! ## The residue as a product -/

theorem delay_eq {N : ℕ} (h : Reaches N) : delay N = D N h := by
  classical
  apply le_antisymm
  · exact Nat.sInf_le (Nat.find_spec h)
  · exact Nat.find_min' h (Nat.sInf_mem (s := {d | T^[d] N = 1}) h)

theorem delay_eq_of {N d : ℕ} (h1 : T^[d] N = 1) (h2 : ∀ m < d, T^[m] N ≠ 1) : delay N = d := by
  apply le_antisymm (show sInf {d | T^[d] N = 1} ≤ d from Nat.sInf_le (s := {d | T^[d] N = 1}) h1)
  by_contra hc
  exact h2 _ (not_le.mp hc) (Nat.sInf_mem (s := {d | T^[d] N = 1}) ⟨d, h1⟩)

theorem resUpTo_mul (N : ℕ) (hN : 1 ≤ N) (d : ℕ) :
    ResUpTo N d * (3 ^ ((range d).filter fun i => T^[i] N % 2 = 1).card * N) =
      2 ^ ((range d).filter fun i => T^[i] N % 2 = 0).card * (T^[d] N : ℕ) := by
  induction d with
  | zero => simp [ResUpTo]
  | succ d ih =>
    have hx := iter_pos N hN d
    rw [ResUpTo, prod_range_succ, ← ResUpTo, Function.iterate_succ_apply', range_add_one,
      filter_insert, filter_insert]
    generalize T^[d] N = x at ih hx ⊢
    have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
      have hT : T (2 * y) = y := by unfold T; split_ifs <;> omega
      rw [ite_eq_right (by omega), ite_eq_left h, card_insert_of_notMem (by simp), hT, factor, ite_eq_right (by omega),
        mul_one, ih, pow_succ]
      push_cast; ring
    · have hT : T x = 3 * x + 1 := by unfold T; split_ifs <;> omega
      rw [ite_eq_left h, ite_eq_right (by omega), card_insert_of_notMem (by simp), hT, factor, ite_eq_left h]
      calc _ = (ResUpTo N d * (3 ^ ((range d).filter fun i => T^[i] N % 2 = 1).card * N)) *
            (3 * (1 + 1 / (3 * (x : ℝ)))) := by rw [pow_succ]; ring
        _ = _ := by rw [ih]; push_cast; field_simp

theorem res_eq {N : ℕ} (hN : 1 ≤ N) (h : Reaches N) : Res N = ResP N h := by
  have h1 := resUpTo_mul N hN (D N h)
  rw [show T^[D N h] N = 1 from Nat.find_spec h, Nat.cast_one, mul_one] at h1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Res, evens, odds, delay_eq h, ← h1, ResP]
  field_simp

/-! ## One step of the orbit -/

theorem res_one : Res 1 = 1 := by
  have h : Reaches 1 := ⟨0, rfl⟩
  have : D 1 h = 0 := by
    rw [← delay_eq h]; exact delay_eq_of rfl (by omega)
  rw [res_eq le_rfl h, ResP, this]; simp [ResUpTo]

theorem reaches_of_T {x : ℕ} (h : Reaches (T x)) : Reaches x := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d + 1, by rw [Function.iterate_succ_apply]; exact hd⟩

theorem res_step {x : ℕ} (hx : 1 ≤ x) (hx1 : x ≠ 1) (h : Reaches (T x)) :
    Res x = factor x * Res (T x) := by
  have hr := reaches_of_T h
  have hD : 1 ≤ D x hr := by
    by_contra h0
    have h2 : T^[D x hr] x = 1 := Nat.find_spec hr
    rw [show D x hr = 0 by omega] at h2
    exact hx1 h2
  have hT : 1 ≤ T x := iter_pos x hx 1
  rw [res_eq hx hr, res_split x hr 1 hD, res_eq hT h]
  simp [ResUpTo]

theorem res_even {y : ℕ} (hy : 1 ≤ y) (h : Reaches y) : Reaches (2 * y) ∧ Res (2 * y) = Res y := by
  have hT : T (2 * y) = y := by unfold T; split_ifs <;> omega
  have h' : Reaches (T (2 * y)) := by rw [hT]; exact h
  refine ⟨reaches_of_T h', ?_⟩
  rw [res_step (by omega) (by omega) h', hT, factor, ite_eq_right (by omega), one_mul]

theorem res_odd {x y : ℕ} (hx : x % 2 = 1) (hx1 : x ≠ 1) (hy : 3 * x + 1 = 2 * y) (h : Reaches y) :
    Reaches x ∧ Res x * x * 3 = Res y * y * 2 := by
  have hT : T x = 2 * y := by unfold T; split_ifs <;> omega
  have h2 := res_even (by omega) h
  have h' : Reaches (T x) := by rw [hT]; exact h2.1
  refine ⟨reaches_of_T h', ?_⟩
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hyr : (3 : ℝ) * x + 1 = 2 * y := by exact_mod_cast hy
  rw [res_step (by omega) hx1 h', hT, h2.2, factor, ite_eq_left hx]
  have : (1 + 1 / (3 * (x : ℝ))) * x * 3 = 3 * x + 1 := by field_simp
  calc _ = Res y * ((1 + 1 / (3 * (x : ℝ))) * x * 3) := by ring
    _ = _ := by rw [this, hyr]; ring

/-! ## The finite computation is correct -/

theorem go_sound (f : ℕ) : ∀ x u w : ℕ, 1 ≤ x → go f x u w = true →
    Reaches x ∧ (u : ℝ) * (Res x * x) ≤ w := by
  induction f with
  | zero => intro x u w _ h; simp [go] at h
  | succ f ih =>
    intro x u w hx h
    rw [go] at h
    rcases Nat.eq_or_lt_of_le hx with h1 | h1
    · subst h1
      simp only [Nat.beq_refl, Bool.cond_true] at h
      refine ⟨⟨0, rfl⟩, ?_⟩
      rw [res_one]
      have : u ≤ w := Nat.le_of_ble_eq_true h
      simpa using (show (u : ℝ) ≤ w by exact_mod_cast this)
    · have hb : Nat.beq x 1 = false := by
        rw [Bool.eq_false_iff]; intro hc; have := Nat.eq_of_beq_eq_true hc; omega
      rw [hb, Bool.cond_false] at h
      rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
      · obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
        rw [h2, show Nat.beq 0 0 = true from rfl, Bool.cond_true, show 2 * y / 2 = y by omega] at h
        obtain ⟨r, i⟩ := ih y _ _ (by omega) h
        obtain ⟨r', e⟩ := res_even (by omega) r
        refine ⟨r', ?_⟩
        rw [e]; push_cast at i ⊢; linarith
      · obtain ⟨y, hy⟩ : ∃ y, 3 * x + 1 = 2 * y := ⟨(3 * x + 1) / 2, by omega⟩
        rw [h2, show Nat.beq 1 0 = false from rfl, Bool.cond_false, hy, show 2 * y / 2 = y by omega] at h
        obtain ⟨r, i⟩ := ih y _ _ (by omega) h
        obtain ⟨r', e⟩ := res_odd h2 (by omega) hy r
        refine ⟨r', ?_⟩
        push_cast at i
        have : (u : ℝ) * (Res x * x * 3) = u * (Res y * y * 2) := by rw [e]
        linarith

theorem res_993 : Res 993 = 2 ^ 61 / (3 ^ 32 * 993) := by
  have hd : delay 993 = 93 := delay_eq_of (by decide +kernel) (by decide +kernel)
  have ho : odds 993 = 32 := by rw [odds, hd]; decide +kernel
  have he : evens 993 = 61 := by rw [evens, hd]; decide +kernel
  rw [Res, ho, he]; norm_num

theorem res_le_993 : ∀ N : ℕ, 1 ≤ N → N < 65536 → Reaches N ∧ Res N ≤ Res 993 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro h1 h2
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · obtain ⟨y, rfl⟩ : ∃ y, N = 2 * y := ⟨N / 2, by omega⟩
      obtain ⟨r, i⟩ := ih y (by omega) (by omega) (by omega)
      obtain ⟨r', e⟩ := res_even (by omega) r
      exact ⟨r', e ▸ i⟩
    · obtain ⟨j, rfl⟩ : ∃ j, N = 2 * j + 1 := ⟨N / 2, by omega⟩
      obtain ⟨r, i⟩ := go_sound _ _ _ _ h1 (table j (by omega))
      refine ⟨r, ?_⟩
      have h0 : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
      rw [res_993, le_div_iff₀ (by positivity)]
      push_cast at i h0 ⊢
      have : (Res (2 * j + 1) * (3 ^ 32 * 993)) * (2 * (j : ℝ) + 1) ≤ 2 ^ 61 * (2 * (j : ℝ) + 1) := by
        linarith
      exact le_of_mul_le_mul_right this h0

/-! ## The bounds -/

theorem res_le_of_bound {M : ℕ} (hM : 3 ≤ M) {R : ℝ}
    (hR : ∀ m, 1 ≤ m → m < M → Reaches m → Res m ≤ R) {N : ℕ} (hN : 1 ≤ N) (h : Reaches N) :
    Res N ≤ R * Real.exp (1 / ((M : ℝ) - 1)) *
      (1 + 3 * oddsFrom M N / ((M : ℝ) - 1)) ^ (1 / 9 : ℝ) := by
  classical
  obtain ⟨j0, -, hj, hb⟩ := residue_bound M hM R
    (fun m hm h1 h2 => by rw [← res_eq h1 hm]; exact hR m h1 h2 hm) N h hN
  rw [res_eq hN h]
  refine hb.trans ?_
  have hMr : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hx : 0 < (M : ℝ) - 1 := by linarith
  have hR0 : 0 ≤ R := by
    have := hR 1 le_rfl (by omega) ⟨0, rfl⟩
    rw [res_one] at this; linarith
  have hjd : j0 ≤ delay N := by
    by_contra hc
    have h1 := hj (delay N) (by omega)
    rw [delay_eq h, show T^[D N h] N = 1 from Nat.find_spec h] at h1
    omega
  have hcard : ((range j0).filter fun i => T^[i] N % 2 = 1).card ≤ oddsFrom M N := by
    apply card_le_card
    intro i hi
    rw [mem_filter, mem_range] at hi ⊢
    exact ⟨by omega, hi.2, hj i hi.1⟩
  have hc' : ((((range j0).filter fun i => T^[i] N % 2 = 1).card : ℕ) : ℝ) ≤ oddsFrom M N := by
    exact_mod_cast hcard
  generalize ((range j0).filter fun i => T^[i] N % 2 = 1).card = k at hc'
  generalize oddsFrom M N = K at hc'
  have hz : 0 < 1 + 3 * (K : ℝ) / ((M : ℝ) - 1) := by positivity
  rw [Real.rpow_def_of_pos hz, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hR0
  apply Real.exp_le_exp.mpr
  have hl : Real.log (((M : ℝ) - 1 + 3 * k) / ((M : ℝ) - 1)) ≤
      Real.log (1 + 3 * (K : ℝ) / ((M : ℝ) - 1)) := by
    apply Real.log_le_log (by positivity)
    rw [add_div, div_self hx.ne']
    gcongr
  have h3 : 1 / (3 * (M : ℝ)) ≤ 1 / (3 * ((M : ℝ) - 1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h4 : 1 / (3 * ((M : ℝ) - 1)) = (1 / ((M : ℝ) - 1)) / 3 := by field_simp
  have h5 : 0 ≤ 1 / ((M : ℝ) - 1) := by positivity
  linarith

theorem res_le {N : ℕ} (hN : 1 ≤ N) (h : Reaches N) :
    Res N ≤ Res 993 * Real.exp (1 / 65535) * (1 + oddsFrom 65536 N / 21845) ^ (1 / 9 : ℝ) := by
  have := res_le_of_bound (M := 65536) (by norm_num) (fun m h1 h2 _ => (res_le_993 m h1 h2).2) hN h
  have e : (3 : ℝ) * oddsFrom 65536 N / (((65536 : ℕ) : ℝ) - 1) = oddsFrom 65536 N / 21845 := by
    push_cast; ring
  rw [e] at this
  norm_num at this ⊢
  exact this

theorem oddsFrom_of_two_le_res {N : ℕ} (hN : 1 ≤ N) (h : Reaches N) (h2 : 2 ≤ Res N) :
    1445000 < oddsFrom 65536 N := by
  by_contra hc
  have hk : (oddsFrom 65536 N : ℝ) ≤ 1445000 := by exact_mod_cast not_lt.mp hc
  have hb := h2.trans (res_le hN h)
  have hk0 : (0 : ℝ) ≤ oddsFrom 65536 N := Nat.cast_nonneg _
  generalize (oddsFrom 65536 N : ℝ) = k at hk hk0 hb
  have hz : 0 ≤ 1 + k / 21845 := by positivity
  have h9 : ((1 + k / 21845) ^ (1 / 9 : ℝ)) ^ 9 = 1 + k / 21845 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
  have he : Real.exp (1 / 65535) ≤ 65535 / 65534 := by
    have h1 := Real.add_one_le_exp (-(1 / 65535 : ℝ))
    rw [Real.exp_neg] at h1
    have h3 := Real.exp_pos (1 / 65535)
    rw [le_inv_comm₀ (by norm_num) h3] at h1
    refine h1.trans (by norm_num)
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb 9
  rw [mul_pow, mul_pow, h9, res_993] at hp
  have he9 := pow_le_pow_left₀ (Real.exp_pos _).le he 9
  have hz' : 1 + k / 21845 ≤ 1 + 1445000 / 21845 := by gcongr
  have : (2 ^ 61 / (3 ^ 32 * 993) : ℝ) ^ 9 * Real.exp (1 / 65535) ^ 9 * (1 + k / 21845) ≤
      (2 ^ 61 / (3 ^ 32 * 993) : ℝ) ^ 9 * (65535 / 65534) ^ 9 * (1 + 1445000 / 21845) := by gcongr
  have h' := hp.trans this
  norm_num at h'

theorem res_lt_two {N : ℕ} (hN : 1 ≤ N) (h : Reaches N) (hO : odds N ≤ 1445000) : Res N < 2 := by
  by_contra hc
  have h1 := oddsFrom_of_two_le_res hN h (not_lt.mp hc)
  have h2 : oddsFrom 65536 N ≤ odds N := by
    apply card_le_card
    intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1⟩
  omega

theorem one_le_res {N : ℕ} (hN : 1 ≤ N) (h : Reaches N) : 1 ≤ Res N := by
  rw [res_eq hN h, ResP, ResUpTo]
  apply Finset.one_le_prod₀
  intro i _
  unfold factor
  split_ifs
  · have : (0 : ℝ) ≤ 1 / (3 * ((T^[i] N : ℕ) : ℝ)) := by positivity
    linarith
  · exact le_rfl

/-- The number of halvings is determined by `N` and the number of odd terms. -/
theorem two_pow_evens {N : ℕ} (hN : 1 ≤ N) (h : Reaches N) (hO : odds N ≤ 1445000) :
    3 ^ odds N * N ≤ 2 ^ evens N ∧ 2 ^ evens N < 2 * (3 ^ odds N * N) := by
  have h1 := one_le_res hN h
  have h2 := res_lt_two hN h hO
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < 3 ^ odds N * N := by positivity
  rw [Res, le_div_iff₀ hp, one_mul] at h1
  rw [Res, div_lt_iff₀ hp] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end CollatzResidue
