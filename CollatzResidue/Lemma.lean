/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib
public import CollatzResidue.Defs

@[expose] public section

open Real Finset

namespace CollatzResidue

/-! ## Arithmetic -/

theorem gap_six (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (ha2 : a % 2 = 1) (hb2 : b % 2 = 1) (hc2 : c % 2 = 1)
    (ha3 : a % 3 ≠ 0) (hb3 : b % 3 ≠ 0) (hc3 : c % 3 ≠ 0) : a + 6 ≤ c := by
  have r : ∀ x : ℕ, x % 2 = 1 → x % 3 ≠ 0 → x % 6 = 1 ∨ x % 6 = 5 := by
    intro x h2 h3
    omega
  rcases r a ha2 ha3 with h | h <;> rcases r b hb2 hb3 with h' | h' <;>
    rcases r c hc2 hc3 with h'' | h'' <;> omega

/-- Increasing odd numbers `≥ M` that are not multiples of `3` satisfy `M + 3 j ≤ f j + 1`. -/
theorem separation (M w : ℕ) (f : ℕ → ℕ) (hmono : ∀ i, i + 1 < w → f i < f (i + 1))
    (himpar : ∀ i, i < w → f i % 2 = 1) (htres : ∀ i, i < w → f i % 3 ≠ 0)
    (hM : 0 < w → M ≤ f 0) : ∀ j, j < w → M + 3 * j ≤ f j + 1 := by
  have par : ∀ j, (j < w → M + 3 * j ≤ f j + 1) ∧ (j + 1 < w → M + 3 * (j + 1) ≤ f (j + 1) + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun h => by have := hM h; omega, fun h => ?_⟩
      have h0 := hmono 0 h
      have i0 := himpar 0 (by omega)
      have i1 := himpar (0 + 1) h
      have := hM (by omega)
      omega
    | succ n ih =>
      refine ⟨ih.2, fun h => ?_⟩
      have s := gap_six (f n) (f (n + 1)) (f (n + 1 + 1)) (hmono n (by omega)) (hmono (n + 1) h)
        (himpar n (by omega)) (himpar (n + 1) (by omega)) (himpar (n + 1 + 1) h)
        (htres n (by omega)) (htres (n + 1) (by omega)) (htres (n + 1 + 1) h)
      have := ih.1 (by omega)
      omega
  intro j hj
  exact (par j).1 hj

/-! ## Analysis -/

theorem term_le_log (t : ℝ) (ht : 0 < t) :
    1 / (3 * (t + 3)) ≤ (1 / 9) * Real.log ((t + 3) / t) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (t + 3) / t) (by positivity)
  have e : 1 - ((t + 3) / t)⁻¹ = 3 / (t + 3) := by
    field_simp
    ring
  rw [e] at h
  have e2 : 1 / (3 * (t + 3)) = (1 / 9) * (3 / (t + 3)) := by
    field_simp
    ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem sum_le_log (x0 : ℝ) (hx : 0 < x0) (k : ℕ) :
    ∑ j ∈ range (k + 1), 1 / (3 * (x0 + 3 * (j : ℝ))) ≤
      1 / (3 * x0) + (1 / 9) * Real.log ((x0 + 3 * (k : ℝ)) / x0) := by
  induction k with
  | zero => simp [hx.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : 0 < x0 + 3 * (n : ℝ) := by positivity
    have hp := term_le_log (x0 + 3 * (n : ℝ)) hn
    have hlog : Real.log ((x0 + 3 * ((n + 1 : ℕ) : ℝ)) / x0) =
        Real.log ((x0 + 3 * (n : ℝ)) / x0) +
          Real.log ((x0 + 3 * (n : ℝ) + 3) / (x0 + 3 * (n : ℝ))) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have e : x0 + 3 * ((n + 1 : ℕ) : ℝ) = x0 + 3 * (n : ℝ) + 3 := by
      push_cast
      ring
    rw [hlog]
    rw [e]
    linarith

/-- The bound for the product; the hypothesis is only about the `k + 1` factors that occur. -/
theorem prod_le_exp (M : ℕ) (hM : 2 ≤ M) (k : ℕ) (a : ℕ → ℕ)
    (ha : ∀ j, j ≤ k → M + 3 * j ≤ a j + 1) :
    ∏ j ∈ range (k + 1), (1 + 1 / (3 * (a j : ℝ))) ≤
      Real.exp (1 / (3 * ((M : ℝ) - 1)) +
        (1 / 9) * Real.log (((M : ℝ) - 1 + 3 * (k : ℝ)) / ((M : ℝ) - 1))) := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hx : 0 < (M : ℝ) - 1 := by linarith
  have bound : ∀ j : ℕ, j ≤ k → (M : ℝ) - 1 + 3 * (j : ℝ) ≤ (a j : ℝ) := by
    intro j hj
    have h' : ((M + 3 * j : ℕ) : ℝ) ≤ ((a j + 1 : ℕ) : ℝ) := by exact_mod_cast ha j hj
    push_cast at h'
    linarith
  calc ∏ j ∈ range (k + 1), (1 + 1 / (3 * (a j : ℝ)))
      ≤ ∏ j ∈ range (k + 1), Real.exp (1 / (3 * ((M : ℝ) - 1 + 3 * (j : ℝ)))) := by
        apply Finset.prod_le_prod₀
        · intro j hj
          have hj' : j ≤ k := by rw [Finset.mem_range] at hj; omega
          have : 0 < (a j : ℝ) := by
            have := bound j hj'
            have : (0 : ℝ) ≤ 3 * (j : ℝ) := by positivity
            linarith
          positivity
        · intro j hj
          have hj' : j ≤ k := by rw [Finset.mem_range] at hj; omega
          have hc := bound j hj'
          have hpos : 0 < (M : ℝ) - 1 + 3 * (j : ℝ) := by positivity
          calc 1 + 1 / (3 * (a j : ℝ)) ≤ Real.exp (1 / (3 * (a j : ℝ))) := by
                have := Real.add_one_le_exp (1 / (3 * (a j : ℝ)))
                linarith
            _ ≤ Real.exp (1 / (3 * ((M : ℝ) - 1 + 3 * (j : ℝ)))) := by
                apply Real.exp_le_exp.mpr
                apply one_div_le_one_div_of_le
                · positivity
                · linarith
    _ = Real.exp (∑ j ∈ range (k + 1), 1 / (3 * ((M : ℝ) - 1 + 3 * (j : ℝ)))) := by
        rw [Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (sum_le_log _ hx k)

/-! ## The orbit -/

open Classical in
/-- The first index at which the orbit is `1`. -/
noncomputable def D (N : ℕ) (h : Reaches N) : ℕ := Nat.find h

/-- The factor of a term of the orbit: `1 + 1 / (3 x)` if it is odd, `1` if it is even. -/
noncomputable def factor (x : ℕ) : ℝ := if x % 2 = 1 then 1 + 1 / (3 * (x : ℝ)) else 1

/-- The product of the factors of the first `d` terms. -/
noncomputable def ResUpTo (N d : ℕ) : ℝ := ∏ i ∈ range d, factor (T^[i] N)

/-- The residue as a product; `res_eq` in `Main.lean` shows that it is `Res N`. -/
noncomputable def ResP (N : ℕ) (h : Reaches N) : ℝ := ResUpTo N (D N h)

theorem factor_pos (x : ℕ) : 0 < factor x := by
  unfold factor
  split_ifs <;> positivity

theorem resUpTo_nonneg (N d : ℕ) : 0 ≤ ResUpTo N d :=
  Finset.prod_nonneg fun _ _ => (factor_pos _).le

theorem resUpTo_add (N a b : ℕ) : ResUpTo N (a + b) = ResUpTo N a * ResUpTo (T^[a] N) b := by
  unfold ResUpTo
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro x _
  rw [← Function.iterate_add_apply, Nat.add_comm]

theorem reaches_iter (N : ℕ) (h : Reaches N) (j : ℕ) (hj : j ≤ D N h) : Reaches (T^[j] N) := by
  classical
  refine ⟨D N h - j, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  exact Nat.find_spec h

theorem D_split (N : ℕ) (h : Reaches N) (j : ℕ) (hj : j ≤ D N h) :
    D N h = j + D (T^[j] N) (reaches_iter N h j hj) := by
  classical
  apply le_antisymm
  · show Nat.find h ≤ _
    apply Nat.find_min' h
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact Nat.find_spec (reaches_iter N h j hj)
  · have : D (T^[j] N) (reaches_iter N h j hj) ≤ D N h - j := by
      show Nat.find _ ≤ _
      apply Nat.find_min'
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
      exact Nat.find_spec h
    omega

/-- `ResP` splits along the orbit. -/
theorem res_split (N : ℕ) (h : Reaches N) (j : ℕ) (hj : j ≤ D N h) :
    ResP N h = ResUpTo N j * ResP (T^[j] N) (reaches_iter N h j hj) := by
  unfold ResP
  rw [D_split N h j hj, resUpTo_add]

theorem iter_pos (N : ℕ) (hN : 1 ≤ N) (i : ℕ) : 1 ≤ T^[i] N := by
  induction i with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize T^[n] N = y at ih ⊢
    unfold T
    split_ifs <;> omega

/-- An orbit that reaches `1` does not repeat a term before that. -/
theorem orbit_ne (N : ℕ) (h : Reaches N) (i j : ℕ) (hij : i < j) (hj : j < D N h) :
    T^[i] N ≠ T^[j] N := by
  classical
  intro he
  set p := j - i with hp_def
  have hp0 : 0 < p := by omega
  have hper : ∀ t, T^[i + p + t] N = T^[i + t] N := by
    intro t
    rw [show i + p = j by omega, Nat.add_comm j t, Function.iterate_add_apply, ← he,
      ← Function.iterate_add_apply, Nat.add_comm t i]
  have hrep : ∀ q s, T^[i + s + q * p] N = T^[i + s] N := by
    intro q
    induction q with
    | zero => intro s; simp
    | succ q ih =>
      intro s
      rw [show i + s + (q + 1) * p = i + p + (s + q * p) by ring, hper, ← Nat.add_assoc]
      exact ih s
  set d := D N h with hd_def
  have hfin : T^[d] N = 1 := Nat.find_spec h
  have hm := Nat.mod_add_div (d - i) p
  set r := (d - i) % p
  set q := (d - i) / p
  have hr : r < p := Nat.mod_lt _ hp0
  have e : d = i + r + q * p := by
    generalize hq : q * p = t at *
    rw [Nat.mul_comm] at hm
    omega
  have h1 : T^[i + r] N = 1 := by rw [← hrep q r, ← e]; exact hfin
  have hlt : i + r < Nat.find h := by
    show i + r < d
    omega
  exact Nat.find_min h hlt h1

/-- If a term is a multiple of `3`, the previous one is even and a multiple of `3`. -/
theorem three_dvd_back (y : ℕ) (h : T y % 3 = 0) : y % 2 = 0 ∧ y % 3 = 0 := by
  unfold T at h
  split_ifs at h <;> omega

/-- If the term `i` is a multiple of `3`, all the previous ones are even. -/
theorem even_before_three_dvd (N : ℕ) : ∀ i, T^[i] N % 3 = 0 → ∀ i' < i, T^[i'] N % 2 = 0 := by
  intro i
  induction i with
  | zero => intro _ i' hi; omega
  | succ n ih =>
    intro h i' hi
    rw [Function.iterate_succ_apply'] at h
    have hh := three_dvd_back _ h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih hh.2 i' hlt
    · subst heq
      exact hh.1

/-! ## The bound -/

theorem residue_bound (M : ℕ) (hM : 3 ≤ M) (Rs : ℝ)
    (hRs : ∀ m (hm : Reaches m), 1 ≤ m → m < M → ResP m hm ≤ Rs)
    (N : ℕ) (hN : Reaches N) (hN1 : 1 ≤ N) :
    ∃ j0 : ℕ, T^[j0] N < M ∧ (∀ i < j0, M ≤ T^[i] N) ∧
      ResP N hN ≤ Rs * Real.exp (1 / (3 * (M : ℝ)) + 1 / (3 * ((M : ℝ) - 1)) +
        (1 / 9) * Real.log (((M : ℝ) - 1 +
          3 * (((range j0).filter (fun i => T^[i] N % 2 = 1)).card : ℝ)) / ((M : ℝ) - 1))) := by
  classical
  have hex : ∃ i, T^[i] N < M := ⟨D N hN, by rw [show T^[D N hN] N = 1 from Nat.find_spec hN]; omega⟩
  set j0 := Nat.find hex with hj0
  have hj0M : T^[j0] N < M := Nat.find_spec hex
  have hantes : ∀ i < j0, M ≤ T^[i] N := fun i hi => by
    have := Nat.find_min hex hi
    omega
  have hj0D : j0 ≤ D N hN := Nat.find_min' hex (by
    rw [show T^[D N hN] N = 1 from Nat.find_spec hN]; omega)
  refine ⟨j0, hj0M, hantes, ?_⟩
  -- 1. split at `j0`
  rw [res_split N hN j0 hj0D]
  have hm := hRs (T^[j0] N) (reaches_iter N hN j0 hj0D) (iter_pos N hN1 j0) hj0M
  -- 2. the part up to `j0` is a product over the odd terms
  set I := (range j0).filter (fun i => T^[i] N % 2 = 1) with hI
  set g : ℕ → ℝ := fun x => 1 + 1 / (3 * (x : ℝ)) with hg
  have tramo : ResUpTo N j0 = ∏ i ∈ I, g (T^[i] N) := by
    unfold ResUpTo
    rw [hI, Finset.prod_filter]
    rfl
  -- 3. from indices to values, which are distinct
  have inj : Set.InjOn (fun i => T^[i] N) I := by
    intro i hi j hj hij
    simp only [hI, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact orbit_ne N hN i j hlt (by omega) hij
    · exact orbit_ne N hN j i hlt (by omega) hij.symm
  set V := I.image (fun i => T^[i] N) with hV
  have values : ∏ i ∈ I, g (T^[i] N) = ∏ v ∈ V, g v := by
    rw [hV, Finset.prod_image inj]
  have hcardV : V.card = I.card := Finset.card_image_of_injOn inj
  have hVimpar : ∀ v ∈ V, v % 2 = 1 := by
    intro v hv
    rw [hV, Finset.mem_image] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    rw [hI, Finset.mem_filter] at hi
    exact hi.2
  have hVM : ∀ v ∈ V, M ≤ v := by
    intro v hv
    rw [hV, Finset.mem_image] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    rw [hI, Finset.mem_filter, Finset.mem_range] at hi
    exact hantes i hi.1
  -- 4. at most one value is a multiple of `3`
  set V3 := V.filter (fun v => v % 3 = 0) with hV3
  set W := V.filter (fun v => ¬ v % 3 = 0) with hW
  have hV3card : V3.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [hV3, Finset.mem_filter, hV, Finset.mem_image] at ha hb
    obtain ⟨⟨i, hi, rfl⟩, ha3⟩ := ha
    obtain ⟨⟨j, hj, rfl⟩, hb3⟩ := hb
    rw [hI, Finset.mem_filter] at hi hj
    by_contra hne
    have hij : i ≠ j := fun e => hne (by rw [e])
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have := even_before_three_dvd N j hb3 i hlt
      omega
    · have := even_before_three_dvd N i ha3 j hlt
      omega
  have partir : ∏ v ∈ V, g v = (∏ v ∈ V3, g v) * ∏ v ∈ W, g v := by
    rw [hV3, hW, Finset.prod_filter_mul_prod_filter_not]
  -- 5. the multiple of `3`, if any, contributes at most `exp (1 / (3 M))`
  have hMr : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have cota3 : ∏ v ∈ V3, g v ≤ Real.exp (1 / (3 * (M : ℝ))) := by
    have each : ∀ v ∈ V3, g v ≤ Real.exp (1 / (3 * (M : ℝ))) := by
      intro v hv
      have hvM : (M : ℝ) ≤ v := by
        have := hVM v (Finset.mem_filter.mp hv).1
        exact_mod_cast this
      calc g v = 1 + 1 / (3 * (v : ℝ)) := rfl
        _ ≤ 1 + 1 / (3 * (M : ℝ)) := by
          have : 1 / (3 * (v : ℝ)) ≤ 1 / (3 * (M : ℝ)) := by
            apply one_div_le_one_div_of_le
            · positivity
            · linarith
          linarith
        _ ≤ Real.exp (1 / (3 * (M : ℝ))) := by
          have := Real.add_one_le_exp (1 / (3 * (M : ℝ)))
          linarith
    have hge : 1 ≤ Real.exp (1 / (3 * (M : ℝ))) := Real.one_le_exp (by positivity)
    calc ∏ v ∈ V3, g v ≤ ∏ v ∈ V3, Real.exp (1 / (3 * (M : ℝ))) := by
          apply Finset.prod_le_prod₀
          · intro v hv
            have : (M : ℝ) ≤ v := by exact_mod_cast hVM v (Finset.mem_filter.mp hv).1
            have : (0 : ℝ) < v := by linarith
            positivity
          · exact each
      _ = Real.exp (1 / (3 * (M : ℝ))) ^ V3.card := Finset.prod_const _
      _ ≤ Real.exp (1 / (3 * (M : ℝ))) ^ 1 := pow_le_pow_right₀ hge hV3card
      _ = Real.exp (1 / (3 * (M : ℝ))) := pow_one _
  -- 6. the other values: separation and the analytic bound
  set w := W.card with hw
  set k := I.card with hk
  have hwk : w ≤ k := by
    rw [hw, ← hcardV, hW]
    exact Finset.card_filter_le _ _
  have hx : 0 < (M : ℝ) - 1 := by linarith
  set B := 1 / (3 * ((M : ℝ) - 1)) + (1 / 9) * Real.log (((M : ℝ) - 1 + 3 * (k : ℝ)) / ((M : ℝ) - 1))
    with hB
  have hlog0 : 0 ≤ Real.log (((M : ℝ) - 1 + 3 * (k : ℝ)) / ((M : ℝ) - 1)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hx]
    have : (0 : ℝ) ≤ 3 * (k : ℝ) := by positivity
    linarith
  have restoW : ∏ v ∈ W, g v ≤ Real.exp B := by
    rcases Nat.eq_zero_or_pos w with h0 | hpos
    · have : W = ∅ := Finset.card_eq_zero.mp h0
      rw [this, Finset.prod_empty]
      apply Real.one_le_exp
      have : (0 : ℝ) ≤ 1 / (3 * ((M : ℝ) - 1)) := by positivity
      rw [hB]
      have : (0 : ℝ) ≤ (1 / 9) * Real.log (((M : ℝ) - 1 + 3 * (k : ℝ)) / ((M : ℝ) - 1)) := by
        positivity
      linarith
    · -- enumerar W en orden creciente
      set e := W.orderEmbOfFin hw.symm with he
      let f : ℕ → ℕ := fun j => if hj : j < w then e ⟨j, hj⟩ else 0
      have hfmem : ∀ j (hj : j < w), f j ∈ W := by
        intro j hj
        simp only [f, dite_eq_left hj]
        exact Finset.orderEmbOfFin_mem W hw.symm _
      have hprod : ∏ v ∈ W, g v = ∏ j ∈ range w, g (f j) := by
        rw [← Finset.map_orderEmbOfFin_univ W hw.symm, Finset.prod_map, ← he]
        rw [← Fin.prod_univ_eq_prod_range]
        apply Finset.prod_congr rfl
        intro i _
        simp only [f, dite_eq_left i.isLt]
        rfl
      have sep := separation M w f
        (fun i hi => by
          simp only [f, dite_eq_left hi, dite_eq_left (show i < w by omega)]
          exact e.strictMono (show (⟨i, by omega⟩ : Fin w) < ⟨i + 1, hi⟩ from by
            rw [Fin.mk_lt_mk]; omega))
        (fun i hi => hVimpar _ (Finset.mem_filter.mp (hfmem i hi)).1)
        (fun i hi => (Finset.mem_filter.mp (hfmem i hi)).2)
        (fun h0 => hVM _ (Finset.mem_filter.mp (hfmem 0 h0)).1)
      obtain ⟨w', hw'⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have hpe := prod_le_exp M (by omega) w' f (fun j hj => sep j (by omega))
      rw [hprod, hw']
      refine le_trans hpe ?_
      apply Real.exp_le_exp.mpr
      rw [hB]
      have hk' : (w' : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show w' ≤ k by omega)
      have : Real.log (((M : ℝ) - 1 + 3 * (w' : ℝ)) / ((M : ℝ) - 1)) ≤
          Real.log (((M : ℝ) - 1 + 3 * (k : ℝ)) / ((M : ℝ) - 1)) := by
        apply Real.log_le_log
        · have : (0 : ℝ) ≤ 3 * (w' : ℝ) := by positivity
          positivity
        · apply div_le_div_of_nonneg_right _ hx.le
          linarith
      linarith
  -- 7. put everything together
  clear_value B
  rw [tramo, values, partir]
  have hR0 : 0 ≤ ResP (T^[j0] N) (reaches_iter N hN j0 hj0D) := resUpTo_nonneg _ _
  have hprodpos : 0 ≤ ∏ v ∈ V3, g v := Finset.prod_nonneg fun v hv => by
    have : (M : ℝ) ≤ v := by exact_mod_cast hVM v (Finset.mem_filter.mp hv).1
    have : (0 : ℝ) < v := by linarith
    positivity
  calc (∏ v ∈ V3, g v) * (∏ v ∈ W, g v) * ResP (T^[j0] N) (reaches_iter N hN j0 hj0D)
      ≤ (Real.exp (1 / (3 * (M : ℝ))) * Real.exp B) * Rs := by
        apply mul_le_mul _ hm hR0 (by positivity)
        exact mul_le_mul cota3 restoW (Finset.prod_nonneg fun v hv => by
          have : (M : ℝ) ≤ v := by exact_mod_cast hVM v (Finset.mem_filter.mp hv).1
          have : (0 : ℝ) < v := by linarith
          positivity) (by positivity)
    _ = Rs * Real.exp (1 / (3 * (M : ℝ)) + B) := by
        rw [Real.exp_add]
        ring
    _ = _ := by
        rw [hB, ← add_assoc]


end CollatzResidue
