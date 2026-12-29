-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiouvilleRegularCovers.Defs
public import LiouvilleRegularCovers.Proofs.WalksEntropy
public import LiouvilleRegularCovers.Proofs.WalksRemoval
public import LiouvilleRegularCovers.Proofs.WalksRange

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace LiouvilleRegularCovers

/-!
# Local Models (`M_root`, `M_tip`, `M_att`) and Removal of `{s_5, s_8, s_9}`

Proves:
1. `finWalkPos_flip_mem_closure`: general conjugate-closure factorization for `walks_remove_element`.
2. `sublinear_rpow_log`: `(K * n^p * log(C * n + 1)) / n → 0` for `0 ≤ p < 1`.
3. The 9 local models `ModelGroup` (`1 M_root + 4 M_tip + 4 M_att`) and `qHat : W9 →* ModelGroup`.
4. `qHat_ker_le_walksK2`: every `u ∈ qHat.ker` acts trivially outside finitely many combs and
   finitely many sites on each comb.
5. `walks_models_kill_special`: if `F` is bounded `μ`-harmonic and factors through `qHat`,
   then `F (a * FreeInvolutions.gen i * b) = F (a * b)` for `i ∈ {4, 7, 8}`.
-/

/-! ### Part 1: Conjugate-closure factorization and sublinear growth helpers -/

lemma finWalkPos_flip_mem_closure {G : Type*} [Group G] (q : W9 →* G)
    (u : W9) (n : ℕ) (w v : Fin n → W9)
    (hflip : ∀ t : Fin n, v t = w t ∨ (w t = 1 ∧ v t = u) ∨ (w t = u ∧ v t = 1)) :
    q (finWalkPos v n) * (q (finWalkPos w n))⁻¹ ∈
      Subgroup.closure { g : G | ∃ t : Fin n, g = q (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) } := by
  set H := Subgroup.closure { g : G | ∃ t : Fin n, g = q (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) }
  suffices ∀ k : ℕ, k ≤ n → q (finWalkPos v k) * (q (finWalkPos w k))⁻¹ ∈ H from this n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simp [finWalkPos, H]
  | succ k ih =>
    intro hk
    have hlt : k < n := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hlt)
    simp only [finWalkPos, dif_pos hlt, map_mul, mul_inv_rev]
    have hrew : q (finWalkPos v k) * q (v ⟨k, hlt⟩) * ((q (w ⟨k, hlt⟩))⁻¹ * (q (finWalkPos w k))⁻¹) =
        (q (finWalkPos v k) * (q (finWalkPos w k))⁻¹) *
        (q (finWalkPos w k) * (q (v ⟨k, hlt⟩) * (q (w ⟨k, hlt⟩))⁻¹) * (q (finWalkPos w k))⁻¹) := by
      group
    rw [hrew]
    refine Subgroup.mul_mem H hprev ?_
    rcases hflip ⟨k, hlt⟩ with heq | ⟨hw1, hvu⟩ | ⟨hwu, hv1⟩
    · rw [heq, mul_inv_cancel, mul_one, mul_inv_cancel]
      exact Subgroup.one_mem H
    · rw [hw1, hvu, map_one, inv_one, mul_one]
      refine Subgroup.subset_closure ⟨⟨k, hlt⟩, ?_⟩
      simp [map_mul, map_inv]
    · rw [hwu, hv1, map_one, one_mul]
      have hmem : q (finWalkPos w k * u * (finWalkPos w k)⁻¹) ∈ H :=
        Subgroup.subset_closure ⟨⟨k, hlt⟩, rfl⟩
      have hinv := Subgroup.inv_mem H hmem
      have hrew2 : (q (finWalkPos w k * u * (finWalkPos w k)⁻¹))⁻¹ =
          q (finWalkPos w k) * (q u)⁻¹ * (q (finWalkPos w k))⁻¹ := by
        simp [map_mul, map_inv, mul_assoc]
      rwa [hrew2] at hinv

lemma sublinear_rpow_log (K C p : ℝ) (hC : 0 ≤ C) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => K * (n : ℝ) ^ p * Real.log (C * (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  -- Use `Real.log x ≤ x ^ ε / ε` with `ε = (1 - p) / 2 > 0`
  let ε : ℝ := (1 - p) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hlog_bound : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ x ^ ε / ε := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have h1 : Real.log (x ^ ε) ≤ x ^ ε := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ε)
      linarith
    rw [Real.log_rpow hx_pos] at h1
    exact (le_div_iff₀' hε).mpr h1
  have hlim_pow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |K * (n : ℝ) ^ p * Real.log (C * (n : ℝ) + 1) / (n : ℝ)| ≤
        (|K| * (C + 1) ^ ε / ε) * (n : ℝ) ^ (-ε) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have harg1 : 1 ≤ C * (n : ℝ) + 1 := by nlinarith
    have hlog_nn : 0 ≤ Real.log (C * (n : ℝ) + 1) := Real.log_nonneg harg1
    have hlog_le : Real.log (C * (n : ℝ) + 1) ≤ ((C + 1) ^ ε / ε) * (n : ℝ) ^ ε := by
      have h1 := hlog_bound (C * (n : ℝ) + 1) harg1
      have h2 : C * (n : ℝ) + 1 ≤ (C + 1) * (n : ℝ) := by nlinarith
      have h3 : (C * (n : ℝ) + 1) ^ ε ≤ ((C + 1) * (n : ℝ)) ^ ε :=
        Real.rpow_le_rpow (by linarith) h2 hε.le
      rw [Real.mul_rpow (by linarith) hn_pos.le] at h3
      calc Real.log (C * (n : ℝ) + 1) ≤ (C * (n : ℝ) + 1) ^ ε / ε := h1
        _ ≤ ((C + 1) ^ ε * (n : ℝ) ^ ε) / ε := div_le_div_of_nonneg_right h3 hε.le
        _ = ((C + 1) ^ ε / ε) * (n : ℝ) ^ ε := by ring
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hn_pos,
      abs_of_nonneg (Real.rpow_nonneg hn_pos.le p), abs_of_nonneg hlog_nn]
    have hexp : (n : ℝ) ^ p * (n : ℝ) ^ ε / (n : ℝ) = (n : ℝ) ^ (-ε) := by
      rw [← Real.rpow_add hn_pos]
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]
      congr 1; dsimp only [ε]; ring
    calc |K| * (n : ℝ) ^ p * Real.log (C * (n : ℝ) + 1) / (n : ℝ)
        ≤ |K| * (n : ℝ) ^ p * (((C + 1) ^ ε / ε) * (n : ℝ) ^ ε) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hn_pos.le
      _ = (|K| * (C + 1) ^ ε / ε) * ((n : ℝ) ^ p * (n : ℝ) ^ ε / (n : ℝ)) := by ring
      _ = (|K| * (C + 1) ^ ε / ε) * (n : ℝ) ^ (-ε) := by rw [hexp]
  refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, hbound⟩) ?_
  simpa only [mul_zero] using hlim_pow.const_mul (|K| * (C + 1) ^ ε / ε)

lemma log_factorial_le (k : ℕ) (M : ℝ) (hM : (k : ℝ) ≤ M) (hM1 : 1 ≤ M) :
    Real.log ((Nat.factorial k : ℕ) : ℝ) ≤ (k : ℝ) * Real.log M := by
  have hfac : (Nat.factorial k : ℝ) ≤ M ^ k := by
    have hkM : ∀ j : ℕ, j ≤ k → (j : ℝ) ≤ M := fun j hj =>
      le_trans (by exact_mod_cast hj) hM
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      refine mul_le_mul (hkM (k + 1) le_rfl)
        (ih (le_trans (by exact_mod_cast Nat.le_succ k) hM) (fun j hj => hkM j (by omega)))
        (by positivity) (by linarith)
  have hpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc Real.log (Nat.factorial k : ℝ)
      ≤ Real.log (M ^ k) := Real.log_le_log hpos hfac
    _ = (k : ℝ) * Real.log M := Real.log_pow M k

/-! ### Part 2: The 9 local models (`M_root`, `4 M_tip`, `4 M_att`) -/

/-- Parity-shifted involutions on `ℕ` for tooth rays. -/
def raySwapZero (d : ℕ) : ℕ :=
  if d % 2 = 0 then d + 1 else d - 1

def raySwapOne (d : ℕ) : ℕ :=
  if d = 0 then 0 else if d % 2 = 1 then d + 1 else d - 1

lemma raySwapZero_invol (d : ℕ) : raySwapZero (raySwapZero d) = d := by
  unfold raySwapZero; split_ifs <;> omega

lemma raySwapOne_invol (d : ℕ) : raySwapOne (raySwapOne d) = d := by
  unfold raySwapOne
  by_cases h0 : d = 0
  · simp [h0]
  · by_cases h1 : d % 2 = 1
    · simp [h0, h1, show d + 1 ≠ 0 by omega, show (d + 1) % 2 ≠ 1 by omega]
    · have hge2 : 2 ≤ d := by omega
      simp [h0, h1, show d - 1 ≠ 0 by omega, show (d - 1) % 2 = 1 by omega]
      omega

lemma swapEvenOdd_shift_even (z k : ℤ) :
    swapEvenOdd (z + 2 * k) = swapEvenOdd z + 2 * k := by
  unfold swapEvenOdd
  have hev : Even (z + 2 * k) ↔ Even z := by
    rw [Int.even_add]; simp [even_two_mul]
  by_cases h : Even z
  · rw [if_pos (hev.mpr h), if_pos h]; ring
  · rw [if_neg (fun h' => h (hev.mp h')), if_neg h]; ring

lemma swapOddEven_shift_even (z k : ℤ) :
    swapOddEven (z + 2 * k) = swapOddEven z + 2 * k := by
  unfold swapOddEven
  have hev : Even (z + 2 * k) ↔ Even z := by
    rw [Int.even_add]; simp [even_two_mul]
  by_cases h : Even z
  · rw [if_pos (hev.mpr h), if_pos h]; ring
  · rw [if_neg (fun h' => h (hev.mp h')), if_neg h]; ring

/-- Site generator for `M_root` on `ℤ`. -/
def rootSiteGenFun (i : Fin 9) (z : ℤ) : ℤ :=
  if i.val = 5 then swapEvenOdd z else if i.val = 6 then swapOddEven z else z

lemma rootSiteGenFun_invol (i : Fin 9) (z : ℤ) :
    rootSiteGenFun i (rootSiteGenFun i z) = z := by
  unfold rootSiteGenFun
  split_ifs
  · exact swapEvenOdd_invol z
  · exact swapOddEven_invol z
  · rfl

def rootSiteGenPerm (i : Fin 9) : Equiv.Perm ℤ where
  toFun := rootSiteGenFun i
  invFun := rootSiteGenFun i
  left_inv := rootSiteGenFun_invol i
  right_inv := rootSiteGenFun_invol i

def rootSitePerm : W9 →* Equiv.Perm ℤ :=
  FreeInvolutions.lift rootSiteGenPerm (fun i => Equiv.ext (rootSiteGenFun_invol i))

/-- Lamp action for `M_root` on `ℤ →₀ ZMod 2`. -/
def rootGenFun (i : Fin 9) (f : ℤ →₀ ZMod 2) : ℤ →₀ ZMod 2 :=
  if i.val = 8 then f + Finsupp.single 0 1
  else f.equivMapDomain (rootSiteGenPerm i)

lemma rootGenFun_invol (i : Fin 9) (f : ℤ →₀ ZMod 2) :
    rootGenFun i (rootGenFun i f) = f := by
  unfold rootGenFun
  split_ifs with h8
  · ext z
    simp only [Finsupp.add_apply, add_assoc]
    have h2 : Finsupp.single (0 : ℤ) (1 : ZMod 2) z + Finsupp.single 0 1 z = 0 := by
      have : (2 : ZMod 2) = 0 := rfl
      calc _ = (2 : ZMod 2) * Finsupp.single (0 : ℤ) (1 : ZMod 2) z := by ring
        _ = 0 := by rw [this, zero_mul]
    rw [h2, add_zero]
  · ext z
    simp only [Finsupp.equivMapDomain_apply]
    change f (rootSiteGenFun i (rootSiteGenFun i z)) = f z
    rw [rootSiteGenFun_invol]

def rootGenPerm (i : Fin 9) : Equiv.Perm (ℤ →₀ ZMod 2) where
  toFun := rootGenFun i
  invFun := rootGenFun i
  left_inv := rootGenFun_invol i
  right_inv := rootGenFun_invol i

def rootAction : W9 →* Equiv.Perm (ℤ →₀ ZMod 2) :=
  FreeInvolutions.lift rootGenPerm (fun i => Equiv.ext (rootGenFun_invol i))

/-- Site generator for `M_tip c p` on `ℕ` (`p = true` means odd tooth length). -/
def tipSiteGenFun (c : Colour) (p : Bool) (i : Fin 9) (d : ℕ) : ℕ :=
  match c with
  | .red =>
    if i.val = 0 then (if p then raySwapOne d else raySwapZero d)
    else if i.val = 1 then (if p then raySwapZero d else raySwapOne d)
    else d
  | .blue =>
    if i.val = 2 then (if p then raySwapOne d else raySwapZero d)
    else if i.val = 3 then (if p then raySwapZero d else raySwapOne d)
    else d

lemma tipSiteGenFun_invol (c : Colour) (p : Bool) (i : Fin 9) (d : ℕ) :
    tipSiteGenFun c p i (tipSiteGenFun c p i d) = d := by
  cases c <;> cases p <;> dsimp only [tipSiteGenFun] <;> split_ifs <;>
    first | exact raySwapOne_invol d | exact raySwapZero_invol d | rfl

def tipSiteGenPerm (c : Colour) (p : Bool) (i : Fin 9) : Equiv.Perm ℕ where
  toFun := tipSiteGenFun c p i
  invFun := tipSiteGenFun c p i
  left_inv := tipSiteGenFun_invol c p i
  right_inv := tipSiteGenFun_invol c p i

def tipSitePerm (c : Colour) (p : Bool) : W9 →* Equiv.Perm ℕ :=
  FreeInvolutions.lift (tipSiteGenPerm c p) (fun i => Equiv.ext (tipSiteGenFun_invol c p i))

/-- Lamp action for `M_tip c p` on `ℕ →₀ ZMod 2`. -/
def tipGenFun (c : Colour) (p : Bool) (i : Fin 9) (f : ℕ →₀ ZMod 2) : ℕ →₀ ZMod 2 :=
  if i.val = 7 then f + Finsupp.single 0 1
  else f.equivMapDomain (tipSiteGenPerm c p i)

lemma tipGenFun_invol (c : Colour) (p : Bool) (i : Fin 9) (f : ℕ →₀ ZMod 2) :
    tipGenFun c p i (tipGenFun c p i f) = f := by
  unfold tipGenFun
  split_ifs with h7
  · ext d
    simp only [Finsupp.add_apply, add_assoc]
    have h2 : Finsupp.single (0 : ℕ) (1 : ZMod 2) d + Finsupp.single 0 1 d = 0 := by
      have : (2 : ZMod 2) = 0 := rfl
      calc _ = (2 : ZMod 2) * Finsupp.single (0 : ℕ) (1 : ZMod 2) d := by ring
        _ = 0 := by rw [this, zero_mul]
    rw [h2, add_zero]
  · ext d
    simp only [Finsupp.equivMapDomain_apply]
    change f (tipSiteGenFun c p i (tipSiteGenFun c p i d)) = f d
    rw [tipSiteGenFun_invol]

def tipGenPerm (c : Colour) (p : Bool) (i : Fin 9) : Equiv.Perm (ℕ →₀ ZMod 2) where
  toFun := tipGenFun c p i
  invFun := tipGenFun c p i
  left_inv := tipGenFun_invol c p i
  right_inv := tipGenFun_invol c p i

def tipAction (c : Colour) (p : Bool) : W9 →* Equiv.Perm (ℕ →₀ ZMod 2) :=
  FreeInvolutions.lift (tipGenPerm c p) (fun i => Equiv.ext (tipGenFun_invol c p i))

/-- Attachment point in `M_att c p` (`p = true` means odd attachment `1`, `p = false` means `0`). -/
def attRoot (p : Bool) : ℤ := if p then 1 else 0

/-- Site generator for `M_att c p` on `ℤ ⊕ ℕ`. -/
def attGenFun (c : Colour) (p : Bool) (i : Fin 9) : (ℤ ⊕ ℕ) → (ℤ ⊕ ℕ)
  | .inl z =>
    if i.val = 4 then (if z = attRoot p then .inr 0 else .inl z)
    else if i.val = 5 then .inl (swapEvenOdd z)
    else if i.val = 6 then .inl (swapOddEven z)
    else .inl z
  | .inr m =>
    if i.val = 4 then (if m = 0 then .inl (attRoot p) else .inr m)
    else match c with
      | .red =>
        if i.val = 0 then .inr (raySwapZero m)
        else if i.val = 1 then .inr (raySwapOne m)
        else .inr m
      | .blue =>
        if i.val = 2 then .inr (raySwapZero m)
        else if i.val = 3 then .inr (raySwapOne m)
        else .inr m

lemma attGenFun_invol (c : Colour) (p : Bool) (i : Fin 9) (x : ℤ ⊕ ℕ) :
    attGenFun c p i (attGenFun c p i x) = x := by
  cases x with
  | inl z =>
    dsimp only [attGenFun]
    by_cases h4 : i.val = 4
    · rw [if_pos h4]
      by_cases hz : z = attRoot p
      · subst hz; simp [attGenFun, h4]
      · simp [attGenFun, h4, hz]
    · rw [if_neg h4]
      by_cases h5 : i.val = 5
      · simp [attGenFun, h4, h5, swapEvenOdd_invol]
      · by_cases h6 : i.val = 6
        · simp [attGenFun, h4, h5, h6, swapOddEven_invol]
        · simp [attGenFun, h4, h5, h6]
  | inr m =>
    dsimp only [attGenFun]
    by_cases h4 : i.val = 4
    · rw [if_pos h4]
      by_cases hm : m = 0
      · subst hm; simp [attGenFun, h4]
      · simp [attGenFun, h4, hm]
    · rw [if_neg h4]
      cases c
      · dsimp only
        by_cases h0 : i.val = 0
        · simp [attGenFun, h4, h0, raySwapZero_invol]
        · by_cases h1 : i.val = 1
          · simp [attGenFun, h4, h0, h1, raySwapOne_invol]
          · simp [attGenFun, h4, h0, h1]
      · dsimp only
        by_cases h2 : i.val = 2
        · simp [attGenFun, h4, h2, raySwapZero_invol]
        · by_cases h3 : i.val = 3
          · simp [attGenFun, h4, h2, h3, raySwapOne_invol]
          · simp [attGenFun, h4, h2, h3]

def attGenPerm (c : Colour) (p : Bool) (i : Fin 9) : Equiv.Perm (ℤ ⊕ ℕ) where
  toFun := attGenFun c p i
  invFun := attGenFun c p i
  left_inv := attGenFun_invol c p i
  right_inv := attGenFun_invol c p i

def attAction (c : Colour) (p : Bool) : W9 →* Equiv.Perm (ℤ ⊕ ℕ) :=
  FreeInvolutions.lift (attGenPerm c p) (fun i => Equiv.ext (attGenFun_invol c p i))

/-- The combined local model group `Γ̂` (`1 M_root + 4 M_tip + 4 M_att`). -/
abbrev ModelGroup :=
  Equiv.Perm (ℤ →₀ ZMod 2) ×
  (Colour × Bool → Equiv.Perm (ℕ →₀ ZMod 2)) ×
  (Colour × Bool → Equiv.Perm (ℤ ⊕ ℕ))

/-- Homomorphism `qHat : W9 →* ModelGroup`. -/
def qHat : W9 →* ModelGroup where
  toFun x := (rootAction x, fun cp => tipAction cp.1 cp.2 x, fun cp => attAction cp.1 cp.2 x)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp

/-! ### Part 3: Affine structure of `rootAction` and `tipAction`, and `qHat.ker ≤ walksK2` -/

lemma rootAction_apply (x : W9) (f : ℤ →₀ ZMod 2) (z : ℤ) :
    rootAction x f z = f ((rootSitePerm x)⁻¹ z) + rootAction x 0 z := by
  have hword : ∀ w : List (Fin 9), ∀ f z,
      (w.map rootGenPerm).prod f z =
        f (((w.map rootSiteGenPerm).prod)⁻¹ z) + (w.map rootGenPerm).prod 0 z := by
    intro w
    induction w with
    | nil => intro f z; simp
    | cons a w ih =>
      intro f z
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, mul_inv_rev]
      change rootGenFun a ((w.map rootGenPerm).prod f) z =
        f (((w.map rootSiteGenPerm).prod)⁻¹ ((rootSiteGenPerm a)⁻¹ z)) +
          rootGenFun a ((w.map rootGenPerm).prod 0) z
      unfold rootGenFun
      split_ifs with h8
      · have hs : rootSiteGenPerm a = 1 := by
          ext y; change rootSiteGenFun a y = y
          have h5 : a.val ≠ 5 := by omega
          have h6 : a.val ≠ 6 := by omega
          simp [rootSiteGenFun, h5, h6]
        rw [hs, inv_one, Equiv.Perm.coe_one, id_eq]
        simp only [Finsupp.add_apply, ih f z]
        ring
      · simp only [Finsupp.equivMapDomain_apply]
        exact ih f ((rootSiteGenPerm a)⁻¹ z)
  exact hword x.word f z

lemma tipAction_apply (c : Colour) (p : Bool) (x : W9) (f : ℕ →₀ ZMod 2) (d : ℕ) :
    tipAction c p x f d = f ((tipSitePerm c p x)⁻¹ d) + tipAction c p x 0 d := by
  have hword : ∀ w : List (Fin 9), ∀ f d,
      (w.map (tipGenPerm c p)).prod f d =
        f (((w.map (tipSiteGenPerm c p)).prod)⁻¹ d) + (w.map (tipGenPerm c p)).prod 0 d := by
    intro w
    induction w with
    | nil => intro f d; simp
    | cons a w ih =>
      intro f d
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, mul_inv_rev]
      change tipGenFun c p a ((w.map (tipGenPerm c p)).prod f) d =
        f (((w.map (tipSiteGenPerm c p)).prod)⁻¹ ((tipSiteGenPerm c p a)⁻¹ d)) +
          tipGenFun c p a ((w.map (tipGenPerm c p)).prod 0) d
      unfold tipGenFun
      split_ifs with h7
      · have hs : tipSiteGenPerm c p a = 1 := by
          ext y; change tipSiteGenFun c p a y = y
          cases c <;> dsimp only [tipSiteGenFun]
          · have h0 : a.val ≠ 0 := by omega
            have h1 : a.val ≠ 1 := by omega
            simp [h0, h1]
          · have h2 : a.val ≠ 2 := by omega
            have h3 : a.val ≠ 3 := by omega
            simp [h2, h3]
        rw [hs, inv_one, Equiv.Perm.coe_one, id_eq]
        simp only [Finsupp.add_apply, ih f d]
        ring
      · simp only [Finsupp.equivMapDomain_apply]
        exact ih f ((tipSiteGenPerm c p a)⁻¹ d)
  exact hword x.word f d

private lemma gradedF2_add_self {dim : ℕ → ℕ} (v : GradedF2 dim) : v + v = 0 := by
  ext h j
  simp only [DirectSum.add_apply, Pi.add_apply, DirectSum.zero_apply, Pi.zero_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc v h j + v h j = (2 : ZMod 2) * v h j := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma zmod2_add_ite {α : Type*} [AddCommGroup α] (v : α) (h2v : v + v = 0)
    (b₁ b₂ : ZMod 2) [Decidable (b₁ + b₂ = 1)] [Decidable (b₁ = 1)] [Decidable (b₂ = 1)] :
    (if b₁ + b₂ = 1 then v else 0) = (if b₁ = 1 then v else 0) + (if b₂ = 1 then v else 0) := by
  have hall : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases hall b₁ with rfl | rfl <;> rcases hall b₂ with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide, h2v]

private lemma trace_root_word (L : LabelledComb ℕ) (w : List (Fin 9)) :
    ∀ (f : CombSite L.comb →₀ GradedF2 L.dim) (z : ℤ),
      (∀ t : ℕ, w.length < (z - L.comb.attach t).natAbs) →
      (w.map (combFibreGenPerm L)).prod f (.spine z) =
        f (.spine (((w.map rootSiteGenPerm).prod)⁻¹ z)) +
          (if (w.map rootGenPerm).prod 0 z = 1 then L.rootVec else 0) := by
  induction w with
  | nil =>
    intro f z _
    simp
  | cons a w ih =>
    intro f z hfar
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, mul_inv_rev]
    have hfar_tail : ∀ z' : ℤ, (z' - z).natAbs ≤ 1 →
        ∀ t : ℕ, w.length < (z' - L.comb.attach t).natAbs := by
      intro z' hz' t
      have ht := hfar t
      simp only [List.length_cons] at ht
      omega
    have hno_att : ¬ ∃ t : ℕ, L.comb.attach t = z := by
      rintro ⟨t, ht⟩
      have := hfar t
      rw [ht, sub_self, Int.natAbs_zero] at this
      simp only [List.length_cons] at this
      omega
    change combFibreGenFun L a ((w.map (combFibreGenPerm L)).prod f) (.spine z) =
      f (.spine (((w.map rootSiteGenPerm).prod)⁻¹ ((rootSiteGenPerm a)⁻¹ z))) +
        (if rootGenFun a ((w.map rootGenPerm).prod 0) z = 1 then L.rootVec else 0)
    unfold combFibreGenFun rootGenFun
    by_cases h8 : a.val = 8
    · rw [if_pos h8, if_pos h8]
      have hs : rootSiteGenPerm a = 1 := by
        ext y; change rootSiteGenFun a y = y
        have h5 : a.val ≠ 5 := by omega
        have h6 : a.val ≠ 6 := by omega
        simp [rootSiteGenFun, h5, h6]
      rw [hs, inv_one, Equiv.Perm.coe_one, id_eq]
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [ih f z (hfar_tail z (by omega))]
      have hsing : Finsupp.single (CombSite.root (C := L.comb)) L.rootVec (.spine z) =
          if Finsupp.single (0 : ℤ) (1 : ZMod 2) z = 1 then L.rootVec else 0 := by
        by_cases hz0 : z = 0
        · subst hz0; simp [CombSite.root]
        · have hne : CombSite.spine (C := L.comb) z ≠ CombSite.root := fun h => hz0 (CombSite.spine.inj h)
          simp [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hz0]
      rw [hsing, add_assoc]
      congr 1
      exact (zmod2_add_ite L.rootVec (gradedF2_add_self L.rootVec) _ _).symm
    · rw [if_neg h8, if_neg h8]
      by_cases h7 : a.val = 7
      · rw [if_pos h7]
        rw [combTipAction_apply]
        have htip : tipLabelAt L (.spine z) = LinearEquiv.refl (ZMod 2) _ := rfl
        have hs : rootSiteGenPerm a = 1 := by
          ext y; change rootSiteGenFun a y = y
          have h5 : a.val ≠ 5 := by omega
          have h6 : a.val ≠ 6 := by omega
          simp [rootSiteGenFun, h5, h6]
        rw [htip, hs, inv_one, Equiv.Perm.coe_one, id_eq]
        simp only [LinearEquiv.refl_apply, Finsupp.equivMapDomain_apply]
        exact ih f z (hfar_tail z (by omega))
      · rw [if_neg h7]
        simp only [Finsupp.equivMapDomain_apply]
        have hsite : (combGenPerm L.comb a).symm (.spine z) = .spine ((rootSiteGenPerm a)⁻¹ z) := by
          change combGenSiteFun L.comb a (.spine z) = .spine (rootSiteGenFun a z)
          dsimp only [combGenSiteFun, rootSiteGenFun]
          by_cases h4 : a.val = 4
          · rw [if_pos h4, dif_neg hno_att, if_neg (by omega : a.val ≠ 5), if_neg (by omega : a.val ≠ 6)]
          · rw [if_neg h4]
            by_cases h5 : a.val = 5
            · rw [if_pos h5, if_pos h5]
            · rw [if_neg h5, if_neg h5]
              by_cases h6 : a.val = 6
              · rw [if_pos h6, if_pos h6]
              · rw [if_neg h6, if_neg h6]
        rw [hsite]
        have hstep : (((rootSiteGenPerm a)⁻¹ z) - z).natAbs ≤ 1 := by
          change (rootSiteGenFun a z - z).natAbs ≤ 1
          unfold rootSiteGenFun
          split_ifs
          · unfold swapEvenOdd; split_ifs <;> omega
          · unfold swapOddEven; split_ifs <;> omega
          · omega
        exact ih f ((rootSiteGenPerm a)⁻¹ z) (hfar_tail _ hstep)

private lemma tooth_matches_tipSite (C : Comb ℕ) (t k : ℕ) (hk2 : 2 ≤ k) (hkl : k ≤ C.len t)
    (i : Fin 9) :
    let d := C.len t - k
    let c := C.colour t
    let p := decide (C.len t % 2 = 1)
    let d' := tipSiteGenFun c p i d
    ∃ (hd : d' < C.len t),
      combGenSiteFun C i (.tooth t k (by omega) hkl) =
        .tooth t (C.len t - d') (Nat.sub_pos_of_lt hd) (Nat.sub_le _ _) := by
  dsimp only
  have hodd : ∀ l k : ℕ, 2 ≤ k → k ≤ l →
      let d := l - k
      let p := decide (l % 2 = 1)
      let d' := if p then raySwapOne d else raySwapZero d
      d' < l ∧ toothSwapOdd l k = l - d' := by
    intro l k hk2 hkl
    dsimp only
    unfold toothSwapOdd raySwapOne raySwapZero
    by_cases hp : l % 2 = 1
    · simp only [hp, decide_true, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  have heven : ∀ l k : ℕ, 2 ≤ k → k ≤ l →
      let d := l - k
      let p := decide (l % 2 = 1)
      let d' := if p then raySwapZero d else raySwapOne d
      d' < l ∧ toothSwapEven l k = l - d' := by
    intro l k hk2 hkl
    dsimp only
    unfold toothSwapEven raySwapOne raySwapZero
    by_cases hp : l % 2 = 1
    · simp only [hp, decide_true, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  have hk_ne1 : k ≠ 1 := by omega
  cases hc : C.colour t
  · dsimp only [combGenSiteFun, tipSiteGenFun]
    rw [hc]
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0; subst hi
      simp only [Fin.val_zero, ↓reduceIte]
      have h := hodd (C.len t) k hk2 hkl
      refine ⟨h.1, ?_⟩; congr 1; exact h.2
    · by_cases h1 : i.val = 1
      · have hi : i = 1 := Fin.ext h1; subst hi
        simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have h := heven (C.len t) k hk2 hkl
        refine ⟨h.1, ?_⟩; congr 1; exact h.2
      · simp only [h0, h1, ↓reduceIte, show Colour.red ≠ Colour.blue by decide, and_false,
          hk_ne1, ite_self]
        refine ⟨by omega, ?_⟩; congr 1; omega
  · dsimp only [combGenSiteFun, tipSiteGenFun]
    rw [hc]
    by_cases h2 : i.val = 2
    · have hi : i = 2 := Fin.ext h2; subst hi
      simp only [show (2 : Fin 9).val = 2 from rfl, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have h := hodd (C.len t) k hk2 hkl
      refine ⟨h.1, ?_⟩; congr 1; exact h.2
    · by_cases h3 : i.val = 3
      · have hi : i = 3 := Fin.ext h3; subst hi
        simp only [show (3 : Fin 9).val = 3 from rfl, show (3 : ℕ) ≠ 0 by decide,
          show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
        have h := heven (C.len t) k hk2 hkl
        refine ⟨h.1, ?_⟩; congr 1; exact h.2
      · simp only [h2, h3, ↓reduceIte, show Colour.blue ≠ Colour.red by decide, and_false,
          hk_ne1, ite_self]
        refine ⟨by omega, ?_⟩; congr 1; omega

private lemma trace_tip_word (L : LabelledComb ℕ) (t : ℕ) (w : List (Fin 9)) :
    let c := L.comb.colour t
    let p := decide (L.comb.len t % 2 = 1)
    ∀ (f : CombSite L.comb →₀ GradedF2 L.dim) (k : ℕ) (hk : w.length + 2 ≤ k) (hkl : k ≤ L.comb.len t),
      let d := L.comb.len t - k
      let dEnd := ((w.map (tipSiteGenPerm c p)).prod)⁻¹ d
      ∃ (hd : dEnd < L.comb.len t),
        (w.map (combFibreGenPerm L)).prod f (.tooth t k (by omega) hkl) =
          (if (w.map (tipGenPerm c p)).prod 0 d = 1 then L.label t else LinearEquiv.refl (ZMod 2) _)
            (f (.tooth t (L.comb.len t - dEnd) (Nat.sub_pos_of_lt hd) (Nat.sub_le _ _))) := by
  dsimp only
  set c := L.comb.colour t
  set p := decide (L.comb.len t % 2 = 1)
  induction w with
  | nil =>
    intro f k hk hkl
    simp only [List.length_nil] at hk
    refine ⟨by simp; omega, ?_⟩
    simp only [List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq, inv_one,
      Finsupp.zero_apply, zero_ne_one, ↓reduceIte, LinearEquiv.refl_apply]
    congr 1; congr 1; omega
  | cons a w ih =>
    intro f k hk hkl
    simp only [List.length_cons] at hk
    have hk2 : 2 ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, mul_inv_rev]
    change ∃ hd, combFibreGenFun L a ((w.map (combFibreGenPerm L)).prod f) (.tooth t k hk1 hkl) =
      (if tipGenFun c p a ((w.map (tipGenPerm c p)).prod 0) (L.comb.len t - k) = 1
        then L.label t else LinearEquiv.refl (ZMod 2) _)
        (f (.tooth t (L.comb.len t - ((w.map (tipSiteGenPerm c p)).prod)⁻¹ ((tipSiteGenPerm c p a)⁻¹ (L.comb.len t - k)))
          (Nat.sub_pos_of_lt hd) (Nat.sub_le _ _)))
    unfold combFibreGenFun tipGenFun
    by_cases h8 : a.val = 8
    · rw [if_pos h8, if_neg (by omega : a.val ≠ 7)]
      have hs : tipSiteGenPerm c p a = 1 := by
        ext y; change tipSiteGenFun c p a y = y
        cases c <;> dsimp only [tipSiteGenFun] <;> simp [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega,
          show a.val ≠ 2 by omega, show a.val ≠ 3 by omega]
      rw [hs, inv_one, Equiv.Perm.coe_one, id_eq]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.equivMapDomain_apply]
      have hne_root : CombSite.tooth t k hk1 hkl ≠ CombSite.root := fun h => by cases h
      rw [Finsupp.single_eq_of_ne hne_root, add_zero]
      exact ih f k (by omega) hkl
    · rw [if_neg h8]
      by_cases h7 : a.val = 7
      · rw [if_pos h7, if_pos h7, combTipAction_apply]
        have hs : tipSiteGenPerm c p a = 1 := by
          ext y; change tipSiteGenFun c p a y = y
          cases c <;> dsimp only [tipSiteGenFun] <;> simp [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega,
            show a.val ≠ 2 by omega, show a.val ≠ 3 by omega]
        rw [hs, inv_one, Equiv.Perm.coe_one, id_eq]
        obtain ⟨hd, hrec⟩ := ih f k (by omega) hkl
        refine ⟨hd, ?_⟩
        rw [hrec]
        generalize f (.tooth t (L.comb.len t - ((w.map (tipSiteGenPerm c p)).prod)⁻¹ (L.comb.len t - k))
          (Nat.sub_pos_of_lt hd) (Nat.sub_le _ _)) = v
        set b := (w.map (tipGenPerm c p)).prod 0 (L.comb.len t - k)
        have hall : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        by_cases htip : k = L.comb.len t
        · have hd0 : L.comb.len t - k = 0 := by omega
          have htl : tipLabelAt L (.tooth t k hk1 hkl) = L.label t := by
            simp [tipLabelAt, htip]
          have hsum : ((w.map (tipGenPerm c p)).prod 0 + Finsupp.single (0 : ℕ) (1 : ZMod 2)) (L.comb.len t - k) = b + 1 := by
            change b + Finsupp.single (0 : ℕ) (1 : ZMod 2) (L.comb.len t - k) = b + 1
            rw [hd0, Finsupp.single_eq_same]
          rw [htl]
          rcases hall b with hb0 | hb1
          · have hsum' : ((w.map (tipGenPerm c p)).prod 0 + Finsupp.single (0 : ℕ) (1 : ZMod 2)) (L.comb.len t - k) = 1 := by
              rw [hsum, hb0, zero_add]
            rw [if_neg (by rw [hb0]; decide), if_pos hsum']; rfl
          · have hsum' : ((w.map (tipGenPerm c p)).prod 0 + Finsupp.single (0 : ℕ) (1 : ZMod 2)) (L.comb.len t - k) ≠ 1 := by
              rw [hsum, hb1]; decide
            rw [if_pos hb1, if_neg hsum', L.label_invol]; rfl
        · have hdne : L.comb.len t - k ≠ 0 := by omega
          have htl : tipLabelAt L (.tooth t k hk1 hkl) = LinearEquiv.refl (ZMod 2) _ := by
            simp [tipLabelAt, htip]
          have hsum : ((w.map (tipGenPerm c p)).prod 0 + Finsupp.single (0 : ℕ) (1 : ZMod 2)) (L.comb.len t - k) = b := by
            change ((w.map (tipGenPerm c p)).prod 0) (L.comb.len t - k) + Finsupp.single (0 : ℕ) (1 : ZMod 2) (L.comb.len t - k) = b
            rw [Finsupp.single_eq_of_ne hdne, add_zero]
          rw [htl, LinearEquiv.refl_apply]
          by_cases hb1 : b = 1
          · rw [if_pos hb1, if_pos (hsum.trans hb1)]
          · rw [if_neg hb1, if_neg (by rw [hsum]; exact hb1)]
      · rw [if_neg h7, if_neg h7]
        simp only [Finsupp.equivMapDomain_apply]
        obtain ⟨hd'_lt, hmatch⟩ := tooth_matches_tipSite L.comb t k hk2 hkl a
        set d' := tipSiteGenFun c p a (L.comb.len t - k)
        have hd'_le : d' ≤ L.comb.len t - k + 1 := by
          have : ∀ c' p' d, tipSiteGenFun c' p' a d ≤ d + 1 := by
            intro c' p' d
            cases c' <;> cases p' <;> dsimp only [tipSiteGenFun] <;> split_ifs <;>
              first | (unfold raySwapOne; split_ifs <;> omega) | (unfold raySwapZero; split_ifs <;> omega) | omega
          exact this c p (L.comb.len t - k)
        have hk'_ge : w.length + 2 ≤ L.comb.len t - d' := by omega
        have hk'_le : L.comb.len t - d' ≤ L.comb.len t := Nat.sub_le _ _
        have hsite : (combGenPerm L.comb a).symm (.tooth t k hk1 hkl) =
            .tooth t (L.comb.len t - d') (Nat.sub_pos_of_lt hd'_lt) hk'_le := hmatch
        rw [hsite]
        obtain ⟨hd, hrec⟩ := ih f (L.comb.len t - d') hk'_ge hk'_le
        have hsub_back : L.comb.len t - (L.comb.len t - d') = d' := by omega
        have hd' : ((w.map (tipSiteGenPerm c p)).prod)⁻¹ d' < L.comb.len t := by
          rwa [hsub_back] at hd
        refine ⟨hd', ?_⟩
        rw [hrec]
        simp only [hsub_back]
        rfl

/-- Embedding of the local neighborhood of attachment `t` into `ℤ ⊕ ℕ`. -/
private def attEmbed (C : Comb ℕ) (t : ℕ) : CombSite C → (ℤ ⊕ ℕ)
  | .spine z => .inl (z - (C.attach t - attRoot (decide (C.attach t % 2 = 1))))
  | .tooth _ k _ _ => .inr (k - 1)

private def attUnembed (C : Comb ℕ) (t : ℕ) : (ℤ ⊕ ℕ) → CombSite C
  | .inl z => .spine (z + (C.attach t - attRoot (decide (C.attach t % 2 = 1))))
  | .inr m =>
    if h : m + 1 ≤ C.len t then .tooth t (m + 1) (by omega) h else CombSite.root

private lemma attEmbed_shift_even (C : Comb ℕ) (t : ℕ) :
    ∃ q : ℤ, C.attach t - attRoot (decide (C.attach t % 2 = 1)) = 2 * q := by
  unfold attRoot
  by_cases h : C.attach t % 2 = 1
  · rw [if_pos (decide_eq_true h)]
    exact ⟨(C.attach t - 1) / 2, by omega⟩
  · rw [if_neg (by simp [h])]
    exact ⟨C.attach t / 2, by omega⟩

private lemma trace_att_word (L : LabelledComb ℕ) (t : ℕ) (w : List (Fin 9)) :
    let c := L.comb.colour t
    let p := decide (L.comb.attach t % 2 = 1)
    ∀ (f : CombSite L.comb →₀ GradedF2 L.dim) (y : CombSite L.comb),
      -- `y` is either on the spine or on tooth `t`
      ((∃ z, y = .spine z) ∨ (∃ k hk1 hkl, y = .tooth t k hk1 hkl)) →
      -- ball of radius `w.length` around `y` avoids root, tip of `t`, and all other attachments `t' ≠ t`
      w.length < combDist y CombSite.root →
      w.length < combDist y (CombSite.tip t) →
      (∀ t' : ℕ, t' ≠ t → w.length < combDist y (.spine (L.comb.attach t'))) →
      (w.map (combFibreGenPerm L)).prod f y =
        f (attUnembed L.comb t (((w.map (attGenPerm c p)).prod)⁻¹ (attEmbed L.comb t y))) := by
  dsimp only
  set c := L.comb.colour t
  set p := decide (L.comb.attach t % 2 = 1)
  obtain ⟨qshift, hshift⟩ := attEmbed_shift_even L.comb t
  induction w with
  | nil =>
    intro f y hy _ htip _
    simp only [List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq, inv_one]
    rcases hy with ⟨z, rfl⟩ | ⟨k, hk1, hkl, rfl⟩
    · simp [attEmbed, attUnembed]
    · have hk_lt : k < L.comb.len t := by
        simp only [combDist, CombSite.tip, ↓reduceIte, List.length_nil] at htip
        omega
      simp only [attEmbed, attUnembed]
      rw [dif_pos (by omega : k - 1 + 1 ≤ L.comb.len t)]
      congr 1; congr 1; omega
  | cons a w ih =>
    intro f y hy hroot htip hother
    simp only [List.length_cons] at hroot htip hother
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, mul_inv_rev]
    change combFibreGenFun L a ((w.map (combFibreGenPerm L)).prod f) y =
      f (attUnembed L.comb t (((w.map (attGenPerm c p)).prod)⁻¹ ((attGenPerm c p a)⁻¹ (attEmbed L.comb t y))))
    -- Step 1: `a = 8` (rootVec) and `a = 7` (tipLabelAt) act as identity at `y` since `y ≠ root`, `y ≠ tip`!
    have hy_ne_root : y ≠ CombSite.root := by
      intro heq; subst heq; simp [combDist, CombSite.root] at hroot
    have hy_ne_tip : ∀ t', y ≠ CombSite.tip t' := by
      intro t' heq
      rcases hy with ⟨z, rfl⟩ | ⟨k, hk1, hkl, rfl⟩
      · cases heq
      · cases heq
        simp [combDist, CombSite.tip] at htip
    have hstep_comb : combFibreGenFun L a ((w.map (combFibreGenPerm L)).prod f) y =
        (w.map (combFibreGenPerm L)).prod f (combGenSiteFun L.comb a y) := by
      unfold combFibreGenFun
      split_ifs with h8 h7
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hy_ne_root, add_zero]
        have hfix : combGenSiteFun L.comb a y = y := by
          have : a = 8 := Fin.ext h8; subst this; cases y <;> rfl
        rw [hfix]
      · rw [combTipAction_apply]
        have hfix : combGenSiteFun L.comb a y = y := by
          have : a = 7 := Fin.ext h7; subst this; cases y <;> rfl
        rw [hfix]
        cases y with
        | spine _ => rfl
        | tooth j k hk1 hkl =>
          dsimp only [tipLabelAt]
          have hkne : k ≠ L.comb.len j := fun hkeq => hy_ne_tip j (by simp [CombSite.tip, hkeq])
          rw [if_neg hkne]; rfl
      · simp only [Finsupp.equivMapDomain_apply]; rfl
    rw [hstep_comb]
    -- Step 2: check `combGenSiteFun L.comb a y` matches `attGenFun c p a (attEmbed L.comb t y)` and stays in the neighborhood!
    have hdist_step : ∀ z₀ : CombSite L.comb,
        ((combDist (combGenSiteFun L.comb a y) z₀ : ℤ) - (combDist y z₀ : ℤ)).natAbs ≤ 1 := by
      intro z₀
      -- Every generator changes `combDist` to any fixed site by at most 1
      cases y with
      | spine z =>
        dsimp only [combGenSiteFun]
        split_ifs with h4 hex h5 h6
        · cases z₀ with
          | spine z' =>
            simp only [combDist, hex.choose_spec]; omega
          | tooth j' k' _ _ =>
            simp only [combDist, hex.choose_spec]
            by_cases hj : hex.choose = j'
            · subst hj; simp only [↓reduceIte, sub_self, Int.natAbs_zero, zero_add]; omega
            · simp only [if_neg hj]; omega
        · simp
        · cases z₀ with
          | spine z' => simp only [combDist]; unfold swapEvenOdd; split_ifs <;> omega
          | tooth j' k' _ _ => simp only [combDist]; unfold swapEvenOdd; split_ifs <;> omega
        · cases z₀ with
          | spine z' => simp only [combDist]; unfold swapOddEven; split_ifs <;> omega
          | tooth j' k' _ _ => simp only [combDist]; unfold swapOddEven; split_ifs <;> omega
        · simp
      | tooth j k hk1 hkl =>
        rcases combGenSiteFun_tooth_step_aux L.comb a j k hk1 hkl with ⟨hk1eq, hsp⟩ | ⟨k', hk1', hkl', hto, h12⟩
        · rw [hsp]; subst hk1eq
          cases z₀ with
          | spine z' => simp only [combDist]; omega
          | tooth j' k' _ _ =>
            simp only [combDist]
            by_cases hj : j = j'
            · subst hj; simp only [↓reduceIte, sub_self, Int.natAbs_zero, zero_add]; omega
            · simp only [if_neg hj]; omega
        · rw [hto]
          cases z₀ with
          | spine z' => simp only [combDist]; omega
          | tooth j' k'' _ _ =>
            simp only [combDist]
            by_cases hj : j = j'
            · subst hj; simp only [↓reduceIte]; omega
            · simp only [if_neg hj]; omega
    have hmatch :
        ((∃ z, combGenSiteFun L.comb a y = .spine z) ∨ (∃ k hk1 hkl, combGenSiteFun L.comb a y = .tooth t k hk1 hkl)) ∧
        attEmbed L.comb t (combGenSiteFun L.comb a y) = (attGenPerm c p a)⁻¹ (attEmbed L.comb t y) := by
      change _ ∧ attEmbed L.comb t (combGenSiteFun L.comb a y) = attGenFun c p a (attEmbed L.comb t y)
      rcases hy with ⟨z, rfl⟩ | ⟨k, hk1, hkl, rfl⟩
      · dsimp only [combGenSiteFun, attEmbed, attGenFun]
        by_cases h4 : a.val = 4
        · rw [if_pos h4, if_pos h4]
          by_cases hex : ∃ j, L.comb.attach j = z
          · rw [dif_pos hex]
            have hj : hex.choose = t := by
              by_contra hne
              have ho := hother hex.choose hne
              simp only [combDist, hex.choose_spec, sub_self, Int.natAbs_zero] at ho
              omega
            have hza : z - (L.comb.attach t - attRoot p) = attRoot p := by
              have := hex.choose_spec; rw [hj] at this; linarith
            rw [if_pos hza]
            refine ⟨Or.inr ⟨1, le_rfl, Nat.le_trans (by decide) (L.comb.len_ge_three t), ?_⟩, ?_⟩
            · congr 1
            · simp [attEmbed]
          · rw [dif_neg hex]
            have hza : z - (L.comb.attach t - attRoot p) ≠ attRoot p := fun heq =>
              hex ⟨t, by linarith⟩
            rw [if_neg hza]
            exact ⟨Or.inl ⟨z, rfl⟩, rfl⟩
        · rw [if_neg h4, if_neg h4]
          by_cases h5 : a.val = 5
          · rw [if_pos h5, if_pos h5]
            refine ⟨Or.inl ⟨swapEvenOdd z, rfl⟩, ?_⟩
            simp only [attEmbed, Sum.inl.injEq]
            have h1 : z = (z - (L.comb.attach t - attRoot p)) + 2 * qshift := by linarith
            conv_lhs => rw [h1, swapEvenOdd_shift_even]
            linarith
          · rw [if_neg h5, if_neg h5]
            by_cases h6 : a.val = 6
            · rw [if_pos h6, if_pos h6]
              refine ⟨Or.inl ⟨swapOddEven z, rfl⟩, ?_⟩
              simp only [attEmbed, Sum.inl.injEq]
              have h1 : z = (z - (L.comb.attach t - attRoot p)) + 2 * qshift := by linarith
              conv_lhs => rw [h1, swapOddEven_shift_even]
              linarith
            · rw [if_neg h6, if_neg h6]
              exact ⟨Or.inl ⟨z, rfl⟩, rfl⟩
      · have hk_lt : k < L.comb.len t := by
          simp only [combDist, CombSite.tip, ↓reduceIte] at htip; omega
        have hodd_att : toothSwapOdd (L.comb.len t) k - 1 = raySwapZero (k - 1) := by
          unfold toothSwapOdd raySwapZero; split_ifs <;> omega
        have heven_att : toothSwapEven (L.comb.len t) k - 1 = raySwapOne (k - 1) := by
          unfold toothSwapEven raySwapOne; split_ifs <;> omega
        cases hc : L.comb.colour t
        · have hc' : c = .red := hc
          dsimp only [combGenSiteFun, attEmbed, attGenFun]
          rw [hc, hc']
          by_cases h4 : a.val = 4
          · have ha : a = 4 := Fin.ext h4; subst ha
            by_cases hk1eq : k = 1
            · subst hk1eq
              refine ⟨Or.inl ⟨L.comb.attach t, by simp⟩, by simp [attEmbed, p]⟩
            · refine ⟨Or.inr ⟨k, hk1, hkl, by simp [hk1eq]⟩, by simp [attEmbed, hk1eq, show k - 1 ≠ 0 by omega]⟩
          · by_cases h0 : a.val = 0
            · have ha : a = 0 := Fin.ext h0; subst ha
              exact ⟨Or.inr ⟨toothSwapOdd (L.comb.len t) k, toothSwapOdd_ge_one hk1, toothSwapOdd_le hkl, by simp⟩,
                by simp [attEmbed, hodd_att]⟩
            · by_cases h1 : a.val = 1
              · have ha : a = 1 := Fin.ext h1; subst ha
                exact ⟨Or.inr ⟨toothSwapEven (L.comb.len t) k, toothSwapEven_ge_one hk1, toothSwapEven_le hk1 hkl, by simp⟩,
                  by simp [attEmbed, heven_att]⟩
              · refine ⟨Or.inr ⟨k, hk1, hkl, ?_⟩, ?_⟩
                · simp [h0, h1, h4]
                · simp [attEmbed, h0, h1, h4]
        · have hc' : c = .blue := hc
          dsimp only [combGenSiteFun, attEmbed, attGenFun]
          rw [hc, hc']
          by_cases h4 : a.val = 4
          · have ha : a = 4 := Fin.ext h4; subst ha
            by_cases hk1eq : k = 1
            · subst hk1eq
              refine ⟨Or.inl ⟨L.comb.attach t, by simp⟩, by simp [attEmbed, p]⟩
            · refine ⟨Or.inr ⟨k, hk1, hkl, by simp [hk1eq]⟩, by simp [attEmbed, hk1eq, show k - 1 ≠ 0 by omega]⟩
          · by_cases h2 : a.val = 2
            · have ha : a = 2 := Fin.ext h2; subst ha
              exact ⟨Or.inr ⟨toothSwapOdd (L.comb.len t) k, toothSwapOdd_ge_one hk1, toothSwapOdd_le hkl, by simp⟩,
                by simp [attEmbed, hodd_att]⟩
            · by_cases h3 : a.val = 3
              · have ha : a = 3 := Fin.ext h3; subst ha
                exact ⟨Or.inr ⟨toothSwapEven (L.comb.len t) k, toothSwapEven_ge_one hk1, toothSwapEven_le hk1 hkl, by simp⟩,
                  by simp [attEmbed, heven_att]⟩
              · refine ⟨Or.inr ⟨k, hk1, hkl, ?_⟩, ?_⟩
                · simp [h2, h3, h4]
                · simp [attEmbed, h2, h3, h4]
    rw [← hmatch.2]
    refine ih f (combGenSiteFun L.comb a y) hmatch.1 ?_ ?_ ?_
    · have := hdist_step CombSite.root; omega
    · have := hdist_step (CombSite.tip t); omega
    · intro t' ht'; have := hdist_step (.spine (L.comb.attach t')); have := hother t' ht'; omega
  where
    combGenSiteFun_tooth_step_aux (C : Comb ℕ) (i : Fin 9) (j k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ C.len j) :
        (k = 1 ∧ combGenSiteFun C i (.tooth j k hk1 hkl) = .spine (C.attach j)) ∨
        (∃ (k' : ℕ) (hk1' : 1 ≤ k') (hkl' : k' ≤ C.len j),
          combGenSiteFun C i (.tooth j k hk1 hkl) = .tooth j k' hk1' hkl' ∧
          ((k' : ℤ) - (k : ℤ)).natAbs ≤ 1) := by
      dsimp only [combGenSiteFun]
      split_ifs with h0 hc0 h1 hc1 h2 hc2 h3 hc3 h4 hk1eq
      · exact Or.inr ⟨toothSwapOdd (C.len j) k, toothSwapOdd_ge_one hk1, toothSwapOdd_le hkl, rfl,
          by unfold toothSwapOdd; split_ifs <;> omega⟩
      · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩
      · exact Or.inr ⟨toothSwapEven (C.len j) k, toothSwapEven_ge_one hk1, toothSwapEven_le hk1 hkl, rfl,
          by unfold toothSwapEven; split_ifs <;> omega⟩
      · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩
      · exact Or.inr ⟨toothSwapOdd (C.len j) k, toothSwapOdd_ge_one hk1, toothSwapOdd_le hkl, rfl,
          by unfold toothSwapOdd; split_ifs <;> omega⟩
      · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩
      · exact Or.inr ⟨toothSwapEven (C.len j) k, toothSwapEven_ge_one hk1, toothSwapEven_le hk1 hkl, rfl,
          by unfold toothSwapEven; split_ifs <;> omega⟩
      · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩
      · exact Or.inl ⟨hk1eq, rfl⟩
      · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩
      · exact Or.inr ⟨k, hk1, hkl, rfl, by omega⟩

private lemma rootSitePerm_eq_one_of_rootAction_eq_one {u : W9} (h : rootAction u = 1) :
    rootSitePerm u = 1 := by
  ext z
  have hf := congrArg (fun p : Equiv.Perm (ℤ →₀ ZMod 2) => p (Finsupp.single z 1)) h
  have h0 := congrArg (fun p : Equiv.Perm (ℤ →₀ ZMod 2) => p 0) h
  have heval := congrArg (fun g : ℤ →₀ ZMod 2 => g (rootSitePerm u z)) hf
  rw [rootAction_apply] at heval
  have h0z : rootAction u 0 (rootSitePerm u z) = 0 := by rw [h0]; rfl
  rw [h0z, add_zero, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Finsupp.single_eq_same] at heval
  change (1 : ZMod 2) = Finsupp.single z (1 : ZMod 2) (rootSitePerm u z) at heval
  by_contra hne
  simp only [Equiv.Perm.coe_one, id_eq] at hne
  rw [Finsupp.single_eq_of_ne hne] at heval
  exact one_ne_zero heval

private lemma tipSitePerm_eq_one_of_tipAction_eq_one {c : Colour} {p : Bool} {u : W9}
    (h : tipAction c p u = 1) :
    tipSitePerm c p u = 1 := by
  ext d
  have hf := congrArg (fun e : Equiv.Perm (ℕ →₀ ZMod 2) => e (Finsupp.single d 1)) h
  have h0 := congrArg (fun e : Equiv.Perm (ℕ →₀ ZMod 2) => e 0) h
  have heval := congrArg (fun g : ℕ →₀ ZMod 2 => g (tipSitePerm c p u d)) hf
  rw [tipAction_apply] at heval
  have h0d : tipAction c p u 0 (tipSitePerm c p u d) = 0 := by rw [h0]; rfl
  rw [h0d, add_zero, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Finsupp.single_eq_same] at heval
  change (1 : ZMod 2) = Finsupp.single d (1 : ZMod 2) (tipSitePerm c p u d) at heval
  by_contra hne
  simp only [Equiv.Perm.coe_one, id_eq] at hne
  rw [Finsupp.single_eq_of_ne hne] at heval
  exact one_ne_zero heval

private lemma natAbs_sub_comm (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by
  rw [← Int.natAbs_neg, neg_sub]

/-- Any element `u ∈ qHat.ker` fixes all sites on every comb with separation `> 2 * (|u| + 2)`,
and fixes all but finitely many sites on every sparse comb! -/
theorem qHat_ker_mem_fin
    (L : ℕ → LabelledComb ℕ)
    (hsparse : ∀ j : ℕ, (L j).comb.IsSparse)
    (hsep : ∀ j : ℕ, (L j).comb.IsMSeparated (j + 1))
    (u : W9) (hu : qHat u = 1) :
    { j : ℕ | combAction (L j) u ≠ 1 }.Finite ∧
    ∀ j : ℕ, { y : CombSite (L j).comb | ∃ f, combAction (L j) u f y ≠ f y }.Finite := by
  classical
  have hroot_act : rootAction u = 1 := congrArg Prod.fst hu
  have hroot_site : rootSitePerm u = 1 := rootSitePerm_eq_one_of_rootAction_eq_one hroot_act
  have htip_act : ∀ c p, tipAction c p u = 1 := fun c p => congrFun (congrArg (fun x => x.2.1) hu) (c, p)
  have htip_site : ∀ c p, tipSitePerm c p u = 1 := fun c p => tipSitePerm_eq_one_of_tipAction_eq_one (htip_act c p)
  have hatt_act : ∀ c p, attAction c p u = 1 := fun c p => congrFun (congrArg (fun x => x.2.2) hu) (c, p)
  -- Helper: given a comb `L₀` and a site `y` satisfying any of the 3 local hypotheses, `combAction L₀ u f y = f y`!
  have hfix_root : ∀ (L₀ : LabelledComb ℕ) (z : ℤ),
      (∀ t : ℕ, u.word.length < (z - L₀.comb.attach t).natAbs) →
      ∀ f, combAction L₀ u f (.spine z) = f (.spine z) := by
    intro L₀ z hfar f
    change (u.word.map (combFibreGenPerm L₀)).prod f (.spine z) = f (.spine z)
    rw [trace_root_word L₀ u.word f z hfar]
    have hs : (u.word.map rootSiteGenPerm).prod = 1 := hroot_site
    have ha : (u.word.map rootGenPerm).prod = 1 := hroot_act
    rw [hs, ha]
    simp
  have hfix_tip : ∀ (L₀ : LabelledComb ℕ) (t k : ℕ) (hk : u.word.length + 2 ≤ k) (hkl : k ≤ L₀.comb.len t),
      ∀ f, combAction L₀ u f (.tooth t k (by omega) hkl) = f (.tooth t k (by omega) hkl) := by
    intro L₀ t k hk hkl f
    change (u.word.map (combFibreGenPerm L₀)).prod f (.tooth t k (by omega) hkl) = _
    obtain ⟨hd, hrec⟩ := trace_tip_word L₀ t u.word f k hk hkl
    rw [hrec]
    have hs : (u.word.map (tipSiteGenPerm (L₀.comb.colour t) (decide (L₀.comb.len t % 2 = 1)))).prod = 1 :=
      htip_site _ _
    have ha : (u.word.map (tipGenPerm (L₀.comb.colour t) (decide (L₀.comb.len t % 2 = 1)))).prod = 1 :=
      htip_act _ _
    have hsite_eq : CombSite.tooth t (L₀.comb.len t - ((u.word.map (tipSiteGenPerm (L₀.comb.colour t)
        (decide (L₀.comb.len t % 2 = 1)))).prod)⁻¹ (L₀.comb.len t - k)) (Nat.sub_pos_of_lt hd) (Nat.sub_le _ _) =
        CombSite.tooth t k (by omega) hkl := by
      congr 1; rw [hs, inv_one, Equiv.Perm.coe_one, id_eq]; omega
    rw [hsite_eq, ha]
    simp only [Equiv.Perm.coe_one, id_eq, Finsupp.zero_apply, zero_ne_one, ↓reduceIte,
      LinearEquiv.refl_apply]
  have hfix_att : ∀ (L₀ : LabelledComb ℕ) (t : ℕ) (y : CombSite L₀.comb),
      ((∃ z, y = .spine z) ∨ (∃ k hk1 hkl, y = .tooth t k hk1 hkl)) →
      u.word.length < combDist y CombSite.root →
      u.word.length < combDist y (CombSite.tip t) →
      (∀ t' : ℕ, t' ≠ t → u.word.length < combDist y (.spine (L₀.comb.attach t'))) →
      ∀ f, combAction L₀ u f y = f y := by
    intro L₀ t y hy hroot htip hother f
    change (u.word.map (combFibreGenPerm L₀)).prod f y = f y
    rw [trace_att_word L₀ t u.word f y hy hroot htip hother]
    have ha : (u.word.map (attGenPerm (L₀.comb.colour t) (decide (L₀.comb.attach t % 2 = 1)))).prod = 1 :=
      hatt_act _ _
    rw [ha, inv_one, Equiv.Perm.coe_one, id_eq]
    congr 1
    rcases hy with ⟨z, rfl⟩ | ⟨k, hk1, hkl, rfl⟩
    · simp [attEmbed, attUnembed]
    · simp only [attEmbed, attUnembed]
      rw [dif_pos (by omega : k - 1 + 1 ≤ L₀.comb.len t)]
      congr 1; omega
  let M : ℕ := 2 * (u.word.length + 2)
  constructor
  · -- Part (1): For all `j ≥ M`, `(L j).comb` is `(M + 1)`-separated, so `combAction (L j) u = 1`!
    refine Set.Finite.subset (Set.finite_Iio M) ?_
    intro j hj
    change j < M
    by_contra hge
    have hM_le : M < j + 1 := by omega
    obtain ⟨hlen, hatt, hpair⟩ := hsep j
    apply hj
    apply Equiv.ext; intro f; apply Finsupp.ext; intro y
    cases y with
    | tooth t k hk1 hkl =>
      by_cases hk : u.word.length + 2 ≤ k
      · exact hfix_tip (L j) t k hk hkl f
      · refine hfix_att (L j) t (.tooth t k hk1 hkl) (Or.inr ⟨k, hk1, hkl, rfl⟩) ?_ ?_ ?_ f
        · have := hatt t; simp only [combDist, CombSite.root]; dsimp only [M] at *; omega
        · have := hlen t; simp only [combDist, CombSite.tip, ↓reduceIte]; dsimp only [M] at *; omega
        · intro t' ht'
          have hpair' := hpair t t' ht'.symm
          rw [← Int.natCast_natAbs] at hpair'
          simp only [combDist]; dsimp only [M] at *; omega
    | spine z =>
      by_cases hex : ∃ t : ℕ, (z - (L j).comb.attach t).natAbs ≤ u.word.length
      · obtain ⟨t, ht⟩ := hex
        refine hfix_att (L j) t (.spine z) (Or.inl ⟨z, rfl⟩) ?_ ?_ ?_ f
        · have := hatt t; simp only [combDist, CombSite.root]; dsimp only [M] at *; omega
        · have := hlen t; simp only [combDist, CombSite.tip]; dsimp only [M] at *; omega
        · intro t' ht'
          have hpair' := hpair t t' ht'.symm
          rw [← Int.natCast_natAbs] at hpair'
          simp only [combDist]; dsimp only [M] at *; omega
      · push Not at hex
        exact hfix_root (L j) z hex f
  · -- Part (2): For every `j`, by `IsSparse (L j).comb`, only finitely many sites fail the 3 cases!
    intro j
    obtain ⟨F, hF_fin, hF_len, hF_att, hF_pair⟩ := hsparse j M
    let Ffin0 : Finset ℕ := hF_fin.toFinset
    let S0 : ℕ := Ffin0.sup (fun t => ((L j).comb.attach t).natAbs)
    let B0 : ℤ := (S0 : ℤ) + (M : ℤ) + 1
    let closeTeeth : Set ℕ := { t : ℕ | (L j).comb.attach t ∈ Set.Icc (-B0) B0 }
    have hclose_fin : closeTeeth.Finite :=
      Set.Finite.preimage ((L j).comb.attach_inj.injOn) (Set.finite_Icc (-B0) B0)
    let Ffin : Finset ℕ := Ffin0 ∪ hclose_fin.toFinset
    let B : ℤ := B0
    let badSpine : Set (CombSite (L j).comb) :=
      CombSite.spine '' (Set.Icc (-B) B)
    let badTeeth : Set (CombSite (L j).comb) :=
      ⋃ t ∈ Ffin, (fun k : Fin ((L j).comb.len t) =>
        CombSite.tooth t (k.val + 1) (by omega) k.isLt) '' Set.univ
    have hbad_fin : (badSpine ∪ badTeeth).Finite := by
      refine Set.Finite.union (Set.Finite.image _ (Set.finite_Icc (-B) B)) ?_
      exact Ffin.finite_toSet.biUnion fun t _ => Set.Finite.image _ Set.finite_univ
    refine hbad_fin.subset ?_
    intro y hy
    by_contra hnot
    obtain ⟨f, hfne⟩ := hy
    apply hfne
    cases y with
    | tooth t k hk1 hkl =>
      have ht_not_fin : t ∉ Ffin := by
        intro htF
        apply hnot
        refine Or.inr (Set.mem_biUnion htF ?_)
        refine ⟨⟨k - 1, by omega⟩, Set.mem_univ _, ?_⟩
        have hksub : k - 1 + 1 = k := by omega
        dsimp only; simp only [hksub]
      have ht_not : t ∉ F := fun h => ht_not_fin (Finset.mem_union_left _ (hF_fin.mem_toFinset.mpr h))
      have ht_far : B0 < (((L j).comb.attach t).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]
        by_contra hle
        apply ht_not_fin
        exact Finset.mem_union_right _ (hclose_fin.mem_toFinset.mpr (Set.mem_Icc.mpr (abs_le.mp (not_lt.mp hle))))
      by_cases hk : u.word.length + 2 ≤ k
      · exact hfix_tip (L j) t k hk hkl f
      · refine hfix_att (L j) t (.tooth t k hk1 hkl) (Or.inr ⟨k, hk1, hkl, rfl⟩) ?_ ?_ ?_ f
        · have := hF_att t ht_not; simp only [combDist, CombSite.root]; dsimp only [M] at *; omega
        · have := hF_len t ht_not; simp only [combDist, CombSite.tip, ↓reduceIte]; dsimp only [M] at *; omega
        · intro t' ht'
          by_cases ht'F : t' ∈ F
          · have hsup : ((L j).comb.attach t').natAbs ≤ S0 :=
              Finset.le_sup (f := fun s => ((L j).comb.attach s).natAbs) (hF_fin.mem_toFinset.mpr ht'F)
            simp only [combDist]; dsimp only [B0, M] at *; omega
          · have hpair' := hF_pair t t' ht_not ht'F ht'.symm
            rw [← Int.natCast_natAbs] at hpair'
            simp only [combDist]; dsimp only [M] at *; omega
    | spine z =>
      have hz_far : B < (z.natAbs : ℤ) := by
        rw [Int.natCast_natAbs]
        by_contra hle
        apply hnot
        refine Or.inl ⟨z, Set.mem_Icc.mpr (abs_le.mp (not_lt.mp hle)), rfl⟩
      by_cases hex : ∃ t : ℕ, (z - (L j).comb.attach t).natAbs ≤ u.word.length
      · obtain ⟨t, ht⟩ := hex
        have ht_not : t ∉ F := by
          intro htF
          have hsup : ((L j).comb.attach t).natAbs ≤ S0 :=
            Finset.le_sup (f := fun s => ((L j).comb.attach s).natAbs) (hF_fin.mem_toFinset.mpr htF)
          dsimp only [B, B0, M] at *; omega
        refine hfix_att (L j) t (.spine z) (Or.inl ⟨z, rfl⟩) ?_ ?_ ?_ f
        · have := hF_att t ht_not; simp only [combDist, CombSite.root]; dsimp only [M] at *; omega
        · have := hF_len t ht_not; simp only [combDist, CombSite.tip]; dsimp only [M] at *; omega
        · intro t' ht'
          by_cases ht'F : t' ∈ F
          · have hsup : ((L j).comb.attach t').natAbs ≤ S0 :=
              Finset.le_sup (f := fun s => ((L j).comb.attach s).natAbs) (hF_fin.mem_toFinset.mpr ht'F)
            simp only [combDist]; dsimp only [B, B0, M] at *; omega
          · have hpair' := hF_pair t t' ht_not ht'F ht'.symm
            rw [← Int.natCast_natAbs] at hpair'
            simp only [combDist]; dsimp only [M] at *; omega
      · push Not at hex
        exact hfix_root (L j) z hex f

/-! ### Part 4: Linear-growth range bounds on `M_root`, `M_tip`, `M_att`, and killing `{4, 7, 8}` -/

lemma walks_range_root (μ : ExpTailSymmetricLaw) (y₀ : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ((Finset.image (fun t : Fin n => rootSitePerm (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
        ∂(pathMeasure μ) ≤ K * Real.sqrt (n : ℝ) := by
  refine walks_range_linear_growth rootSitePerm μ y₀ (fun z => (z - y₀).natAbs) (by simp) ?_ 2 ?_
  · intro i z
    change (((rootSiteGenFun i z - y₀).natAbs : ℤ) - ((z - y₀).natAbs : ℤ)).natAbs ≤ 1
    unfold rootSiteGenFun; split_ifs
    · unfold swapEvenOdd; split_ifs <;> omega
    · unfold swapOddEven; split_ifs <;> omega
    · omega
  · intro R
    refine ⟨Finset.Icc (y₀ - (R : ℤ)) (y₀ + (R : ℤ)), fun z hz => Finset.mem_Icc.mpr (by omega), ?_⟩
    rw [Int.card_Icc]; omega

lemma walks_range_tip (c : Colour) (p : Bool) (μ : ExpTailSymmetricLaw) (y₀ : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ((Finset.image (fun t : Fin n => tipSitePerm c p (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
        ∂(pathMeasure μ) ≤ K * Real.sqrt (n : ℝ) := by
  refine walks_range_linear_growth (tipSitePerm c p) μ y₀
    (fun k => ((k : ℤ) - (y₀ : ℤ)).natAbs) (by simp) ?_ 2 ?_
  · intro i k
    change ((((tipSiteGenFun c p i k : ℤ) - (y₀ : ℤ)).natAbs : ℤ) - (((k : ℤ) - (y₀ : ℤ)).natAbs : ℤ)).natAbs ≤ 1
    cases c <;> cases p <;> dsimp only [tipSiteGenFun] <;> split_ifs <;>
      first | (unfold raySwapOne; split_ifs <;> omega) | (unfold raySwapZero; split_ifs <;> omega) | omega
  · intro R
    refine ⟨Finset.Icc (y₀ - R) (y₀ + R), fun k hk => Finset.mem_Icc.mpr (by omega), ?_⟩
    rw [Nat.card_Icc]; omega

private def attDist (p : Bool) : (ℤ ⊕ ℕ) → (ℤ ⊕ ℕ) → ℕ
  | .inl z₁, .inl z₂ => (z₁ - z₂).natAbs
  | .inr m₁, .inr m₂ => ((m₁ : ℤ) - (m₂ : ℤ)).natAbs
  | .inl z, .inr m => (z - attRoot p).natAbs + m + 1
  | .inr m, .inl z => (z - attRoot p).natAbs + m + 1

lemma walks_range_att (c : Colour) (p : Bool) (μ : ExpTailSymmetricLaw) (y₀ : ℤ ⊕ ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ((Finset.image (fun t : Fin n => attAction c p (walkPos ω t.val) y₀) Finset.univ).card : ℝ)
        ∂(pathMeasure μ) ≤ K * Real.sqrt (n : ℝ) := by
  refine walks_range_linear_growth (attAction c p) μ y₀ (fun x => attDist p x y₀) ?_ ?_ 4 ?_
  · cases y₀ <;> simp [attDist]
  · intro i x
    change (((attDist p (attGenFun c p i x) y₀ : ℤ) - (attDist p x y₀ : ℤ)).natAbs) ≤ 1
    cases x with
    | inl z =>
      dsimp only [attGenFun]
      split_ifs with h4 hz h5 h6
      · subst hz; cases y₀ with
        | inl z' => simp only [attDist]; rw [natAbs_sub_comm]; omega
        | inr m' => simp only [attDist]; omega
      · omega
      · cases y₀ <;> simp only [attDist] <;> unfold swapEvenOdd <;> split_ifs <;> omega
      · cases y₀ <;> simp only [attDist] <;> unfold swapOddEven <;> split_ifs <;> omega
      · omega
    | inr m =>
      cases c <;> dsimp only [attGenFun] <;> split_ifs with h4 hm
      · subst hm; cases y₀ with
        | inl z' => simp only [attDist]; rw [natAbs_sub_comm]; omega
        | inr m' => simp only [attDist]; omega
      · omega
      · cases y₀ <;> simp only [attDist] <;> unfold raySwapZero <;> split_ifs <;> omega
      · cases y₀ <;> simp only [attDist] <;> unfold raySwapOne <;> split_ifs <;> omega
      · omega
      · subst hm; cases y₀ with
        | inl z' => simp only [attDist]; rw [natAbs_sub_comm]; omega
        | inr m' => simp only [attDist]; omega
      · omega
      · cases y₀ <;> simp only [attDist] <;> unfold raySwapZero <;> split_ifs <;> omega
      · cases y₀ <;> simp only [attDist] <;> unfold raySwapOne <;> split_ifs <;> omega
      · omega
  · intro R
    cases y₀ with
    | inl z₀ =>
      let S1 : Finset (ℤ ⊕ ℕ) := (Finset.Icc (z₀ - (R : ℤ)) (z₀ + (R : ℤ))).image Sum.inl
      let S2 : Finset (ℤ ⊕ ℕ) := (Finset.range (R + 1)).image Sum.inr
      refine ⟨S1 ∪ S2, ?_, ?_⟩
      · intro x hx
        cases x with
        | inl z =>
          simp only [attDist] at hx
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr (by omega)))
        | inr m =>
          simp only [attDist] at hx
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      · have h1 : S1.card ≤ 2 * R + 1 := Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
        have h2 : S2.card ≤ R + 1 := Finset.card_image_le.trans (by simp)
        exact (Finset.card_union_le _ _).trans (by omega)
    | inr m₀ =>
      let S1 : Finset (ℤ ⊕ ℕ) := (Finset.Icc (attRoot p - (R : ℤ)) (attRoot p + (R : ℤ))).image Sum.inl
      let S2 : Finset (ℤ ⊕ ℕ) := (Finset.Icc (m₀ - R) (m₀ + R)).image Sum.inr
      refine ⟨S1 ∪ S2, ?_, ?_⟩
      · intro x hx
        cases x with
        | inl z =>
          simp only [attDist] at hx
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr (by omega)))
        | inr m =>
          simp only [attDist] at hx
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr (by omega)))
      · have h1 : S1.card ≤ 2 * R + 1 := Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
        have h2 : S2.card ≤ 2 * R + 1 := Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
        exact (Finset.card_union_le _ _).trans (by omega)

private lemma card_colour_eq_two : Fintype.card Colour = 2 := by
  have e : Colour ≃ Bool :=
    { toFun := fun | .red => true | .blue => false
      invFun := fun | true => .red | false => .blue
      left_inv := fun c => by cases c <;> rfl
      right_inv := fun b => by cases b <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_bool]

/-- Killing `b⁻¹ * gen i * b` (`i ∈ {4, 7, 8}`) for any bounded `μ`-harmonic `F` factoring through `qHat`. -/
theorem walks_models_kill_special (μ : ExpTailSymmetricLaw)
    (F : W9 → ℝ) (C : ℝ) (hC : ∀ x, |F x| ≤ C)
    (hF : IsWalkHarmonic (MonoidHom.id W9) μ F)
    (hfac : ∀ x y : W9, qHat x = qHat y → F x = F y)
    (i : Fin 9) (hi : i = 4 ∨ i = 7 ∨ i = 8)
    (a b : W9) :
    F (a * FreeInvolutions.gen i * b) = F (a * b) := by
  classical
  let u : W9 := b⁻¹ * FreeInvolutions.gen i * b
  suffices h : ∀ x : W9, F (x * u) = F x by
    have := h (a * b)
    have heq : a * b * u = a * FreeInvolutions.gen i * b := by dsimp only [u]; group
    rwa [heq] at this
  rcases hi with rfl | rfl | rfl
  · -- Case `i = 4`: acts ONLY on the 4 `attAction c p` components, swapping `{inl (attRoot p), inr 0}`!
    let y1 : Colour × Bool → (ℤ ⊕ ℕ) := fun cp => attAction cp.1 cp.2 b⁻¹ (.inl (attRoot cp.2))
    let y2 : Colour × Bool → (ℤ ⊕ ℕ) := fun cp => attAction cp.1 cp.2 b⁻¹ (.inr 0)
    let Rset : ∀ n, (Fin n → W9) → Colour × Bool → Finset (ℤ ⊕ ℕ) := fun n w cp =>
      Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos w t.val) (y1 cp)) Finset.univ ∪
      Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos w t.val) (y2 cp)) Finset.univ
    let B : ∀ n : ℕ, (Fin n → W9) → ℝ := fun n w =>
      ∑ cp : Colour × Bool, ((Rset n w cp).card : ℝ) * Real.log (2 * (n : ℝ) + 1)
    have hB0 : ∀ n w, 0 ≤ B n w := fun n w =>
      Finset.sum_nonneg fun cp _ => mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith))
    have hB_bdd : ∀ n, ∃ M : ℝ, ∀ w, B n w ≤ M := fun n => by
      refine ⟨4 * (2 * (n : ℝ)) * Real.log (2 * (n : ℝ) + 1), fun w => ?_⟩
      have hcard : ∀ cp, ((Rset n w cp).card : ℝ) ≤ 2 * (n : ℝ) := fun cp => by
        have h1 : (Rset n w cp).card ≤ n + n := (Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
        have h2 : ((Rset n w cp).card : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show (Rset n w cp).card ≤ 2 * n by omega)
        push_cast at h2; linarith
      calc B n w ≤ ∑ _cp : Colour × Bool, (2 * (n : ℝ)) * Real.log (2 * (n : ℝ) + 1) :=
            Finset.sum_le_sum fun cp _ => mul_le_mul_of_nonneg_right (hcard cp)
              (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        _ = 4 * (2 * (n : ℝ)) * Real.log (2 * (n : ℝ) + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
              card_colour_eq_two, nsmul_eq_mul]
            push_cast; ring
    have hB_card : ∀ n (w : Fin n → W9), ∃ S : Finset ModelGroup,
        (∀ v : Fin n → W9,
          (∀ t : Fin n, v t = w t ∨ (w t = 1 ∧ v t = u) ∨ (w t = u ∧ v t = 1)) →
          qHat (finWalkPos v n) ∈ S) ∧
        Real.log (S.card : ℝ) ≤ B n w := by
      intro n w
      let H := Subgroup.closure { g : ModelGroup | ∃ t : Fin n, g = qHat (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) }
      -- Every element `g ∈ H` has `g.1 = 1`, `g.2.1 = 1`, and for each `cp`, `g.2.2 cp` fixes everything outside `Rset n w cp`!
      have hH_prop : ∀ g ∈ H, g.1 = 1 ∧ g.2.1 = 1 ∧
          ∀ cp (x : ℤ ⊕ ℕ), x ∉ Rset n w cp → g.2.2 cp x = x := by
        intro g hg
        refine Subgroup.closure_induction (p := fun g _ => g.1 = 1 ∧ g.2.1 = 1 ∧
            ∀ cp x, x ∉ Rset n w cp → g.2.2 cp x = x) ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨t, rfl⟩
          have hr4 : rootAction (FreeInvolutions.gen 4) = 1 := by
            ext f z; change rootGenFun 4 f z = f z
            simp [rootGenFun, rootSiteGenPerm, rootSiteGenFun]
          have ht4 : ∀ c p, tipAction c p (FreeInvolutions.gen 4) = 1 := fun c p => by
            ext f d; change tipGenFun c p 4 f d = f d
            cases c <;> simp [tipGenFun, tipSiteGenPerm, tipSiteGenFun]
          refine ⟨?_, ?_, ?_⟩
          · simp [qHat, u, hr4]
          · funext cp; simp [qHat, u, ht4]
          · intro cp x hx
            have hrew : finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹ =
                (finWalkPos w t.val * b⁻¹) * FreeInvolutions.gen 4 * (finWalkPos w t.val * b⁻¹)⁻¹ := by
              dsimp only [u]; group
            have hq22 : (qHat (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹)).2.2 cp =
                attAction cp.1 cp.2 (finWalkPos w t.val * b⁻¹) *
                attAction cp.1 cp.2 (FreeInvolutions.gen 4) *
                (attAction cp.1 cp.2 (finWalkPos w t.val * b⁻¹))⁻¹ := by
              dsimp only [qHat, MonoidHom.coe_mk, OneHom.coe_mk]
              rw [hrew, map_mul, map_mul, map_inv]
            rw [hq22]
            have hpre : (attAction cp.1 cp.2 (finWalkPos w t.val * b⁻¹))⁻¹ x ≠ .inl (attRoot cp.2) ∧
                (attAction cp.1 cp.2 (finWalkPos w t.val * b⁻¹))⁻¹ x ≠ .inr 0 := by
              constructor <;> intro heq <;> apply hx
              · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩)
                have := congrArg (attAction cp.1 cp.2 (finWalkPos w t.val * b⁻¹)) heq
                simpa [y1, map_mul, Equiv.Perm.mul_apply] using this.symm
              · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩)
                have := congrArg (attAction cp.1 cp.2 (finWalkPos w t.val * b⁻¹)) heq
                simpa [y2, map_mul, Equiv.Perm.mul_apply] using this.symm
            have hfix4 : ∀ z : ℤ ⊕ ℕ, z ≠ .inl (attRoot cp.2) → z ≠ .inr 0 →
                attAction cp.1 cp.2 (FreeInvolutions.gen 4) z = z := by
              intro z hz1 hz2
              change attGenFun cp.1 cp.2 4 z = z
              cases z with
              | inl a =>
                have : a ≠ attRoot cp.2 := fun h => hz1 (congrArg Sum.inl h)
                simp [attGenFun, this]
              | inr m =>
                have : m ≠ 0 := fun h => hz2 (congrArg Sum.inr h)
                simp [attGenFun, this]
            simp only [Equiv.Perm.mul_apply]
            rw [hfix4 _ hpre.1 hpre.2, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        · refine ⟨rfl, rfl, fun _ _ _ => rfl⟩
        · rintro a b _ _ ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
          refine ⟨by simp [ha1, hb1], by simp [ha2, hb2], fun cp x hx => ?_⟩
          simp only [Prod.snd_mul, Pi.mul_apply, Equiv.Perm.mul_apply, hb3 cp x hx, ha3 cp x hx]
        · rintro a _ ⟨ha1, ha2, ha3⟩
          refine ⟨by simp [ha1], by simp [ha2], fun cp x hx => ?_⟩
          have h1 := ha3 cp x hx
          have := congrArg (fun z => (a.2.2 cp)⁻¹ z) h1
          simpa using this.symm
      -- Embed `H` injectively into `Π cp : Colour × Bool, Equiv.Perm (Rset n w cp)`!
      let embed : ↥H → (Π cp : Colour × Bool, Equiv.Perm ↥(Rset n w cp)) := fun g cp =>
        Equiv.Perm.subtypePerm (g.val.2.2 cp) (fun x => by
          constructor
          · intro hx
            by_contra hnot
            have hfix := (hH_prop g.val g.property).2.2 cp x hnot
            rw [hfix] at hx
            exact hnot hx
          · intro hx
            by_contra hnot
            have hinv := (hH_prop g.val⁻¹ (Subgroup.inv_mem H g.property)).2.2 cp (g.val.2.2 cp x) hnot
            have heq : x = g.val.2.2 cp x := by
              have hsym : (g.val⁻¹).2.2 cp (g.val.2.2 cp x) = x := by
                change (g.val.2.2 cp)⁻¹ (g.val.2.2 cp x) = x
                exact Equiv.symm_apply_apply (g.val.2.2 cp) x
              exact hsym.symm.trans hinv
            exact hnot (heq ▸ hx))
      have hinj : Function.Injective embed := by
        intro g₁ g₂ heq
        apply Subtype.ext
        have h1 := hH_prop g₁.val g₁.property
        have h2 := hH_prop g₂.val g₂.property
        apply Prod.ext
        · exact h1.1.trans h2.1.symm
        · apply Prod.ext
          · exact h1.2.1.trans h2.2.1.symm
          · funext cp; ext x
            by_cases hx : x ∈ Rset n w cp
            · have := congrArg (fun f => (f cp ⟨x, hx⟩).val) heq
              exact this
            · exact (h1.2.2 cp x hx).trans (h2.2.2 cp x hx).symm
      letI : Fintype ↥H := Fintype.ofInjective embed hinj
      let S : Finset ModelGroup := Finset.univ.image (fun g : ↥H => g.val * qHat (finWalkPos w n))
      refine ⟨S, ?_, ?_⟩
      · intro v hv
        have hmem := finWalkPos_flip_mem_closure qHat u n w v hv
        refine Finset.mem_image.mpr ⟨⟨qHat (finWalkPos v n) * (qHat (finWalkPos w n))⁻¹, hmem⟩,
          Finset.mem_univ _, by simp⟩
      · have hcardS : S.card ≤ Fintype.card (Π cp : Colour × Bool, Equiv.Perm ↥(Rset n w cp)) :=
          Finset.card_image_le.trans (Fintype.card_le_of_injective embed hinj)
        have hcard_prod : (Fintype.card (Π cp : Colour × Bool, Equiv.Perm ↥(Rset n w cp)) : ℝ) =
            ∏ cp : Colour × Bool, ((Nat.factorial (Rset n w cp).card : ℕ) : ℝ) := by
          rw [Fintype.card_pi]; push_cast
          refine Finset.prod_congr rfl fun cp _ => ?_
          rw [Fintype.card_perm, Fintype.card_coe]
        have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
          refine Nat.cast_pos.mpr (Finset.card_pos.mpr ?_)
          exact ⟨qHat (finWalkPos w n), Finset.mem_image.mpr ⟨⟨1, Subgroup.one_mem H⟩, Finset.mem_univ _, by simp⟩⟩
        calc Real.log (S.card : ℝ)
            ≤ Real.log (∏ cp : Colour × Bool, ((Nat.factorial (Rset n w cp).card : ℕ) : ℝ)) := by
              rw [← hcard_prod]; exact Real.log_le_log hS_pos (by exact_mod_cast hcardS)
          _ = ∑ cp : Colour × Bool, Real.log ((Nat.factorial (Rset n w cp).card : ℕ) : ℝ) :=
              Real.log_prod fun cp _ => by exact_mod_cast (Nat.factorial_pos _).ne'
          _ ≤ B n w := Finset.sum_le_sum fun cp _ => by
              refine log_factorial_le (Rset n w cp).card (2 * (n : ℝ) + 1) ?_ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              have h1 : (Rset n w cp).card ≤ n + n := (Finset.card_union_le _ _).trans
                (Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
              have h2 : ((Rset n w cp).card : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show (Rset n w cp).card ≤ 2 * n by omega)
              push_cast at h2; linarith
    -- Prove `∫ B n / n → 0` via `walks_range_att` + `sublinear_rpow_log`!
    have hB_lim : Tendsto (fun n : ℕ =>
        (∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ)) / (n : ℝ)) atTop (𝓝 0) := by
      have hK : ∀ cp : Colour × Bool, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
          ∫ ω, ((Rset n (fun t : Fin n => ω t.val) cp).card : ℝ) ∂(pathMeasure μ) ≤
            K * Real.sqrt (n : ℝ) := by
        intro cp
        obtain ⟨K1, hK1, hb1⟩ := walks_range_att cp.1 cp.2 μ (y1 cp)
        obtain ⟨K2, hK2, hb2⟩ := walks_range_att cp.1 cp.2 μ (y2 cp)
        refine ⟨K1 + K2, add_nonneg hK1 hK2, fun n hn => ?_⟩
        have hle : ∀ ω : ℕ → W9,
            ((Rset n (fun t : Fin n => ω t.val) cp).card : ℝ) ≤
              ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (walkPos ω t.val) (y1 cp)) Finset.univ).card : ℝ) +
              ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (walkPos ω t.val) (y2 cp)) Finset.univ).card : ℝ) := by
          intro ω
          have heq1 : Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos (fun i : Fin n => ω i.val) t.val) (y1 cp)) Finset.univ =
              Finset.image (fun t : Fin n => attAction cp.1 cp.2 (walkPos ω t.val) (y1 cp)) Finset.univ := by
            congr 1; funext t; rw [finWalkPos_eq_walkPos ω t.val t.isLt.le]
          have heq2 : Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos (fun i : Fin n => ω i.val) t.val) (y2 cp)) Finset.univ =
              Finset.image (fun t : Fin n => attAction cp.1 cp.2 (walkPos ω t.val) (y2 cp)) Finset.univ := by
            congr 1; funext t; rw [finWalkPos_eq_walkPos ω t.val t.isLt.le]
          dsimp only [Rset]; rw [heq1, heq2]
          exact_mod_cast Finset.card_union_le _ _
        have hint_le : ∫ ω, ((Rset n (fun t : Fin n => ω t.val) cp).card : ℝ) ∂(pathMeasure μ) ≤
            (∫ ω, ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (walkPos ω t.val) (y1 cp)) Finset.univ).card : ℝ) ∂(pathMeasure μ)) +
            (∫ ω, ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (walkPos ω t.val) (y2 cp)) Finset.univ).card : ℝ) ∂(pathMeasure μ)) := by
          -- Both sides are finite-cylinder integrals via `pathMeasure_integral_fin`!
          rw [pathMeasure_integral_fin (fun w => ((Rset n w cp).card : ℝ)) (fun _ => Nat.cast_nonneg _) (2 * n : ℝ) (fun w => by
            have h1 : (Rset n w cp).card ≤ n + n := (Finset.card_union_le _ _).trans
              (Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
            have h2 : ((Rset n w cp).card : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show (Rset n w cp).card ≤ 2 * n by omega)
            push_cast at h2; linarith)]
          have hI1 : ∫ ω, ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (walkPos ω t.val) (y1 cp)) Finset.univ).card : ℝ) ∂(pathMeasure μ) =
              ∑' w : Fin n → W9, probN μ n w * ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos w t.val) (y1 cp)) Finset.univ).card : ℝ) := by
            rw [← pathMeasure_integral_fin _ (fun _ => Nat.cast_nonneg _) (n : ℝ) (fun w => by exact_mod_cast (Finset.card_image_le.trans (by simp)))]
            congr 1; funext ω; congr 2; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by rw [finWalkPos_eq_walkPos ω t.val t.isLt.le]⟩
          have hI2 : ∫ ω, ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (walkPos ω t.val) (y2 cp)) Finset.univ).card : ℝ) ∂(pathMeasure μ) =
              ∑' w : Fin n → W9, probN μ n w * ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos w t.val) (y2 cp)) Finset.univ).card : ℝ) := by
            rw [← pathMeasure_integral_fin _ (fun _ => Nat.cast_nonneg _) (n : ℝ) (fun w => by exact_mod_cast (Finset.card_image_le.trans (by simp)))]
            congr 1; funext ω; congr 2; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by rw [finWalkPos_eq_walkPos ω t.val t.isLt.le]⟩
          rw [hI1, hI2]
          have hS1 : Summable (fun w : Fin n → W9 => probN μ n w * ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos w t.val) (y1 cp)) Finset.univ).card : ℝ)) :=
            Summable.of_nonneg_of_le (fun w => mul_nonneg (probN_nonneg μ n w) (Nat.cast_nonneg _))
              (fun w => mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_image_le.trans (by simp))) (probN_nonneg μ n w))
              ((probN_summable μ n).mul_right (n : ℝ))
          have hS2 : Summable (fun w : Fin n → W9 => probN μ n w * ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos w t.val) (y2 cp)) Finset.univ).card : ℝ)) :=
            Summable.of_nonneg_of_le (fun w => mul_nonneg (probN_nonneg μ n w) (Nat.cast_nonneg _))
              (fun w => mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_image_le.trans (by simp))) (probN_nonneg μ n w))
              ((probN_summable μ n).mul_right (n : ℝ))
          have hS0 : Summable (fun w : Fin n → W9 => probN μ n w * ((Rset n w cp).card : ℝ)) :=
            Summable.of_nonneg_of_le (fun w => mul_nonneg (probN_nonneg μ n w) (Nat.cast_nonneg _))
              (fun w => by
                have hle' : ((Rset n w cp).card : ℝ) ≤
                    ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos w t.val) (y1 cp)) Finset.univ).card : ℝ) +
                    ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos w t.val) (y2 cp)) Finset.univ).card : ℝ) := by
                  exact_mod_cast Finset.card_union_le _ _
                have := mul_le_mul_of_nonneg_left hle' (probN_nonneg μ n w)
                linarith) (hS1.add hS2)
          rw [← hS1.tsum_add hS2]
          exact hS0.tsum_le_tsum (fun w => by
            have hle' : ((Rset n w cp).card : ℝ) ≤
                ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos w t.val) (y1 cp)) Finset.univ).card : ℝ) +
                ((Finset.image (fun t : Fin n => attAction cp.1 cp.2 (finWalkPos w t.val) (y2 cp)) Finset.univ).card : ℝ) := by
              exact_mod_cast Finset.card_union_le _ _
            have := mul_le_mul_of_nonneg_left hle' (probN_nonneg μ n w)
            linarith) (hS1.add hS2)
        linarith [hb1 n hn, hb2 n hn]
      choose Kf hKf0 hKfb using hK
      let Ktot : ℝ := ∑ cp : Colour × Bool, Kf cp
      refine squeeze_zero' (Eventually.of_forall fun n => ?_)
        (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
        (sublinear_rpow_log Ktot 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
      · obtain ⟨M, hM⟩ := hB_bdd n
        rw [pathMeasure_integral_fin (B n) (hB0 n) M hM]
        exact div_nonneg (tsum_nonneg fun w => mul_nonneg (probN_nonneg μ n w) (hB0 n w)) (Nat.cast_nonneg n)
      · obtain ⟨M, hM⟩ := hB_bdd n
        rw [pathMeasure_integral_fin (B n) (hB0 n) M hM]
        have hsum : (∑' w : Fin n → W9, probN μ n w * B n w) =
            ∑ cp : Colour × Bool, (∫ ω, ((Rset n (fun t : Fin n => ω t.val) cp).card : ℝ) ∂(pathMeasure μ)) *
              Real.log (2 * (n : ℝ) + 1) := by
          have hrew : (fun w : Fin n → W9 => probN μ n w * B n w) =
              fun w => ∑ cp : Colour × Bool, (probN μ n w * ((Rset n w cp).card : ℝ)) * Real.log (2 * (n : ℝ) + 1) := by
            funext w; dsimp only [B]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hrew, Summable.tsum_finsetSum (fun cp _ => by
            refine (Summable.of_nonneg_of_le (fun w => mul_nonneg (probN_nonneg μ n w) (Nat.cast_nonneg _))
              (fun w => mul_le_mul_of_nonneg_left (by
                have h1 : (Rset n w cp).card ≤ n + n := (Finset.card_union_le _ _).trans
                  (Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
                have h2 : ((Rset n w cp).card : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show (Rset n w cp).card ≤ 2 * n by omega)
                push_cast at h2; linarith) (probN_nonneg μ n w))
              ((probN_summable μ n).mul_right (2 * (n : ℝ)))).mul_right _)]
          refine Finset.sum_congr rfl fun cp _ => ?_
          rw [tsum_mul_right, ← pathMeasure_integral_fin (fun w => ((Rset n w cp).card : ℝ)) (fun _ => Nat.cast_nonneg _) (2 * n : ℝ) (fun w => by
            have h1 : (Rset n w cp).card ≤ n + n := (Finset.card_union_le _ _).trans
              (Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
            have h2 : ((Rset n w cp).card : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show (Rset n w cp).card ≤ 2 * n by omega)
            push_cast at h2; linarith)]
        rw [hsum]
        have hle_sum : (∑ cp : Colour × Bool, (∫ ω, ((Rset n (fun t : Fin n => ω t.val) cp).card : ℝ) ∂(pathMeasure μ)) *
              Real.log (2 * (n : ℝ) + 1)) ≤ Ktot * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (2 * (n : ℝ) + 1) := by
          rw [← Real.sqrt_eq_rpow]
          calc _ ≤ ∑ cp : Colour × Bool, (Kf cp * Real.sqrt (n : ℝ)) * Real.log (2 * (n : ℝ) + 1) :=
                Finset.sum_le_sum fun cp _ => mul_le_mul_of_nonneg_right (hKfb cp n hn)
                  (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            _ = Ktot * Real.sqrt (n : ℝ) * Real.log (2 * (n : ℝ) + 1) := by
                dsimp only [Ktot]; rw [Finset.sum_mul, Finset.sum_mul]
        exact div_le_div_of_nonneg_right hle_sum (Nat.cast_nonneg n)
    exact walks_remove_element qHat μ F C hC hF hfac u B hB0 hB_bdd hB_card hB_lim
  · -- Case `i = 7`: acts ONLY on the 4 `tipAction c p` components by adding `single 0 1`!
    let y0 : Colour × Bool → ℕ := fun cp => tipSitePerm cp.1 cp.2 b⁻¹ 0
    let Rset : ∀ n, (Fin n → W9) → Colour × Bool → Finset ℕ := fun n w cp =>
      Finset.image (fun t : Fin n => tipSitePerm cp.1 cp.2 (finWalkPos w t.val) (y0 cp)) Finset.univ
    let B : ∀ n : ℕ, (Fin n → W9) → ℝ := fun n w =>
      ∑ cp : Colour × Bool, ((Rset n w cp).card : ℝ) * Real.log 2
    have hB0 : ∀ n w, 0 ≤ B n w := fun n w =>
      Finset.sum_nonneg fun cp _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    have hB_bdd : ∀ n, ∃ M : ℝ, ∀ w, B n w ≤ M := fun n => by
      refine ⟨4 * (n : ℝ) * Real.log 2, fun w => ?_⟩
      calc B n w ≤ ∑ _cp : Colour × Bool, (n : ℝ) * Real.log 2 :=
            Finset.sum_le_sum fun cp _ => mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.card_image_le.trans (by simp))) (Real.log_nonneg (by norm_num))
        _ = 4 * (n : ℝ) * Real.log 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
              card_colour_eq_two, nsmul_eq_mul]
            push_cast; ring
    have hB_card : ∀ n (w : Fin n → W9), ∃ S : Finset ModelGroup,
        (∀ v : Fin n → W9,
          (∀ t : Fin n, v t = w t ∨ (w t = 1 ∧ v t = u) ∨ (w t = u ∧ v t = 1)) →
          qHat (finWalkPos v n) ∈ S) ∧
        Real.log (S.card : ℝ) ≤ B n w := by
      intro n w
      let H := Subgroup.closure { g : ModelGroup | ∃ t : Fin n, g = qHat (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) }
      have hH_prop : ∀ g ∈ H, g.1 = 1 ∧ g.2.2 = 1 ∧
          ∀ cp (f : ℕ →₀ ZMod 2), g.2.1 cp f = f + g.2.1 cp 0 ∧
            ∀ d, d ∉ Rset n w cp → g.2.1 cp 0 d = 0 := by
        intro g hg
        refine Subgroup.closure_induction (p := fun g _ => g.1 = 1 ∧ g.2.2 = 1 ∧
            ∀ cp (f : ℕ →₀ ZMod 2), g.2.1 cp f = f + g.2.1 cp 0 ∧
              ∀ d, d ∉ Rset n w cp → g.2.1 cp 0 d = 0) ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨t, rfl⟩
          have hr7 : rootAction (FreeInvolutions.gen 7) = 1 := by
            ext f z; change rootGenFun 7 f z = f z
            simp [rootGenFun, rootSiteGenPerm, rootSiteGenFun]
          have ha7 : ∀ c p, attAction c p (FreeInvolutions.gen 7) = 1 := fun c p => by
            ext x; change attGenFun c p 7 x = x
            cases x <;> cases c <;> simp [attGenFun]
          refine ⟨by simp [qHat, u, hr7], by funext cp; simp [qHat, u, ha7], fun cp f => ?_⟩
          set x := finWalkPos w t.val * b⁻¹
          have hx_site : tipSitePerm cp.1 cp.2 (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) = 1 := by
            have hs7 : tipSitePerm cp.1 cp.2 (FreeInvolutions.gen 7) = 1 := by
              ext d; change tipSiteGenFun cp.1 cp.2 7 d = d
              cases cp.1 <;> simp [tipSiteGenFun]
            simp [u, hs7]
          have hact : ∀ f', tipAction cp.1 cp.2 (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) f' =
              f' + Finsupp.single (tipSitePerm cp.1 cp.2 x 0) 1 := by
            intro f'
            ext d
            rw [tipAction_apply, hx_site, inv_one, Equiv.Perm.coe_one, id_eq, Finsupp.add_apply]
            congr 1
            have hrew : finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹ = x * FreeInvolutions.gen 7 * x⁻¹ := by
              dsimp only [x, u]; group
            rw [hrew, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            have h7app : ∀ g, tipAction cp.1 cp.2 (FreeInvolutions.gen 7) g = g + Finsupp.single 0 1 := fun g => by
              ext k; change tipGenFun cp.1 cp.2 7 g k = _; simp [tipGenFun]
            rw [h7app, tipAction_apply, Finsupp.add_apply]
            have hzero : tipAction cp.1 cp.2 x (tipAction cp.1 cp.2 x⁻¹ 0) d = 0 := by
              rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
            rw [tipAction_apply] at hzero
            have hchar2 : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> decide
            have hadd : tipAction cp.1 cp.2 x⁻¹ 0 ((tipSitePerm cp.1 cp.2 x)⁻¹ d) +
                Finsupp.single (0 : ℕ) (1 : ZMod 2) ((tipSitePerm cp.1 cp.2 x)⁻¹ d) +
                tipAction cp.1 cp.2 x 0 d =
                Finsupp.single (0 : ℕ) (1 : ZMod 2) ((tipSitePerm cp.1 cp.2 x)⁻¹ d) := by
              have htmp : tipAction cp.1 cp.2 x⁻¹ 0 ((tipSitePerm cp.1 cp.2 x)⁻¹ d) +
                  tipAction cp.1 cp.2 x 0 d = 0 := hzero
              calc _ = (tipAction cp.1 cp.2 x⁻¹ 0 ((tipSitePerm cp.1 cp.2 x)⁻¹ d) + tipAction cp.1 cp.2 x 0 d) +
                    Finsupp.single (0 : ℕ) (1 : ZMod 2) ((tipSitePerm cp.1 cp.2 x)⁻¹ d) := by ring
                _ = _ := by rw [htmp, zero_add]
            rw [hadd]
            by_cases hd : d = tipSitePerm cp.1 cp.2 x 0
            · subst hd; rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]; simp
            · have hd' : (tipSitePerm cp.1 cp.2 x)⁻¹ d ≠ 0 := fun heq => hd (by
                have := congrArg (tipSitePerm cp.1 cp.2 x) heq; simpa using this)
              rw [Finsupp.single_eq_of_ne hd, Finsupp.single_eq_of_ne hd']
          have h0 : tipAction cp.1 cp.2 (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) 0 =
              Finsupp.single (tipSitePerm cp.1 cp.2 x 0) 1 := by
            simpa using hact 0
          refine ⟨by change tipAction _ _ _ f = f + tipAction _ _ _ 0; rw [hact f, h0], fun d hd => ?_⟩
          change tipAction _ _ _ 0 d = 0
          rw [h0]
          have hne : d ≠ tipSitePerm cp.1 cp.2 x 0 := fun heq => hd (by
            refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
            simpa [x, y0, map_mul, Equiv.Perm.mul_apply] using heq.symm)
          exact Finsupp.single_eq_of_ne hne
        · exact ⟨rfl, rfl, fun _ _ => ⟨by simp, fun _ _ => rfl⟩⟩
        · rintro a b _ _ ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
          refine ⟨by simp [ha1, hb1], by simp [ha2, hb2], fun cp f => ?_⟩
          have hmul : ∀ f', (a * b).2.1 cp f' = f' + (b.2.1 cp 0 + a.2.1 cp 0) := fun f' => by
            simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, Equiv.Perm.mul_apply]
            rw [(hb3 cp f').1, (ha3 cp _).1, add_assoc]
          have h0 : (a * b).2.1 cp 0 = b.2.1 cp 0 + a.2.1 cp 0 := by simpa using hmul 0
          refine ⟨by rw [hmul f, h0], fun d hd => ?_⟩
          rw [h0, Finsupp.coe_add, Pi.add_apply, (hb3 cp 0).2 d hd, (ha3 cp 0).2 d hd, add_zero]
        · rintro a _ ⟨ha1, ha2, ha3⟩
          refine ⟨by simp [ha1], by simp [ha2], fun cp f => ?_⟩
          have hchar2 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> decide
          have hinv_f : ∀ f', (a⁻¹).2.1 cp f' = f' + a.2.1 cp 0 := fun f' => by
            have h1 := (ha3 cp (f' + a.2.1 cp 0)).1
            have h2 : f' + a.2.1 cp 0 + a.2.1 cp 0 = f' := by
              ext d; simp only [Finsupp.coe_add, Pi.add_apply, add_assoc, hchar2, add_zero]
            rw [h2] at h1
            have := congrArg (fun g => (a.2.1 cp)⁻¹ g) h1
            simpa using this.symm
          have h0 : (a⁻¹).2.1 cp 0 = a.2.1 cp 0 := by simpa using hinv_f 0
          refine ⟨by rw [hinv_f f, h0], fun d hd => ?_⟩
          rw [h0]; exact (ha3 cp 0).2 d hd
      let embed : ↥H → (Π cp : Colour × Bool, ↥(Rset n w cp) → ZMod 2) :=
        fun g cp d => g.val.2.1 cp 0 d.val
      have hinj : Function.Injective embed := by
        intro g₁ g₂ heq
        apply Subtype.ext
        have h1 := hH_prop g₁.val g₁.property
        have h2 := hH_prop g₂.val g₂.property
        apply Prod.ext
        · exact h1.1.trans h2.1.symm
        · apply Prod.ext
          · funext cp; ext f d
            rw [(h1.2.2 cp f).1, (h2.2.2 cp f).1, Finsupp.add_apply, Finsupp.add_apply]
            congr 1
            by_cases hd : d ∈ Rset n w cp
            · exact congrFun (congrFun heq cp) ⟨d, hd⟩
            · exact ((h1.2.2 cp f).2 d hd).trans ((h2.2.2 cp f).2 d hd).symm
          · exact h1.2.1.trans h2.2.1.symm
      letI : Fintype ↥H := Fintype.ofInjective embed hinj
      let S : Finset ModelGroup := Finset.univ.image (fun g : ↥H => g.val * qHat (finWalkPos w n))
      refine ⟨S, ?_, ?_⟩
      · intro v hv
        have hmem := finWalkPos_flip_mem_closure qHat u n w v hv
        refine Finset.mem_image.mpr ⟨⟨qHat (finWalkPos v n) * (qHat (finWalkPos w n))⁻¹, hmem⟩,
          Finset.mem_univ _, by simp⟩
      · have hcardS : S.card ≤ Fintype.card (Π cp : Colour × Bool, ↥(Rset n w cp) → ZMod 2) :=
          Finset.card_image_le.trans (Fintype.card_le_of_injective embed hinj)
        have hcard_prod : (Fintype.card (Π cp : Colour × Bool, ↥(Rset n w cp) → ZMod 2) : ℝ) =
            ∏ cp : Colour × Bool, (2 : ℝ) ^ (Rset n w cp).card := by
          rw [Fintype.card_pi]; push_cast
          refine Finset.prod_congr rfl fun cp _ => by simp [Fintype.card_fun, ZMod.card]
        have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
          refine Nat.cast_pos.mpr (Finset.card_pos.mpr ?_)
          exact ⟨qHat (finWalkPos w n), Finset.mem_image.mpr ⟨⟨1, Subgroup.one_mem H⟩, Finset.mem_univ _, by simp⟩⟩
        calc Real.log (S.card : ℝ)
            ≤ Real.log (∏ cp : Colour × Bool, (2 : ℝ) ^ (Rset n w cp).card) := by
              rw [← hcard_prod]; exact Real.log_le_log hS_pos (by exact_mod_cast hcardS)
          _ = ∑ cp : Colour × Bool, Real.log ((2 : ℝ) ^ (Rset n w cp).card) :=
              Real.log_prod fun _ _ => by positivity
          _ = B n w := Finset.sum_congr rfl fun cp _ => Real.log_pow 2 _
    have hB_lim : Tendsto (fun n : ℕ =>
        (∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ)) / (n : ℝ)) atTop (𝓝 0) := by
      have hK : ∀ cp : Colour × Bool, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
          ∫ ω, ((Rset n (fun t : Fin n => ω t.val) cp).card : ℝ) ∂(pathMeasure μ) ≤
            K * Real.sqrt (n : ℝ) := by
        intro cp
        obtain ⟨K, hK0, hKb⟩ := walks_range_tip cp.1 cp.2 μ (y0 cp)
        refine ⟨K, hK0, fun n hn => ?_⟩
        have heq : (fun ω : ℕ → W9 => ((Rset n (fun t : Fin n => ω t.val) cp).card : ℝ)) =
            (fun ω => ((Finset.image (fun t : Fin n => tipSitePerm cp.1 cp.2 (walkPos ω t.val) (y0 cp)) Finset.univ).card : ℝ)) := by
          funext ω; congr 2; ext d; simp only [Rset, Finset.mem_image, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by rw [finWalkPos_eq_walkPos ω t.val t.isLt.le]⟩
        rw [heq]; exact hKb n hn
      choose Kf hKf0 hKfb using hK
      let Ktot : ℝ := (∑ cp : Colour × Bool, Kf cp) * Real.log 2
      have hlim0 : Tendsto (fun n : ℕ => Ktot * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (0 * (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) :=
        sublinear_rpow_log Ktot 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
      have hsqrt_lim : Tendsto (fun n : ℕ => Ktot * Real.sqrt (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => Ktot * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            tendsto_natCast_atTop_atTop).const_mul Ktot
        refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
        dsimp only
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [Real.sqrt_eq_rpow]
        have : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_sub hn_pos]; norm_num
        rw [mul_div_assoc, this]
      refine squeeze_zero' (Eventually.of_forall fun n => ?_)
        (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩) hsqrt_lim
      · obtain ⟨M, hM⟩ := hB_bdd n
        rw [pathMeasure_integral_fin (B n) (hB0 n) M hM]
        exact div_nonneg (tsum_nonneg fun w => mul_nonneg (probN_nonneg μ n w) (hB0 n w)) (Nat.cast_nonneg n)
      · obtain ⟨M, hM⟩ := hB_bdd n
        rw [pathMeasure_integral_fin (B n) (hB0 n) M hM]
        have hsum : (∑' w : Fin n → W9, probN μ n w * B n w) =
            ∑ cp : Colour × Bool, (∫ ω, ((Rset n (fun t : Fin n => ω t.val) cp).card : ℝ) ∂(pathMeasure μ)) * Real.log 2 := by
          have hrew : (fun w : Fin n → W9 => probN μ n w * B n w) =
              fun w => ∑ cp : Colour × Bool, (probN μ n w * ((Rset n w cp).card : ℝ)) * Real.log 2 := by
            funext w; dsimp only [B]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hrew, Summable.tsum_finsetSum (fun cp _ =>
            (Summable.of_nonneg_of_le (fun w => mul_nonneg (probN_nonneg μ n w) (Nat.cast_nonneg _))
              (fun w => mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_image_le.trans (by simp))) (probN_nonneg μ n w))
              ((probN_summable μ n).mul_right (n : ℝ))).mul_right _)]
          refine Finset.sum_congr rfl fun cp _ => ?_
          rw [tsum_mul_right, ← pathMeasure_integral_fin (fun w => ((Rset n w cp).card : ℝ)) (fun _ => Nat.cast_nonneg _) (n : ℝ)
            (fun w => by exact_mod_cast (Finset.card_image_le.trans (by simp)))]
        rw [hsum]
        have hle_sum : (∑ cp : Colour × Bool, (∫ ω, ((Rset n (fun t : Fin n => ω t.val) cp).card : ℝ) ∂(pathMeasure μ)) * Real.log 2) ≤
            Ktot * Real.sqrt (n : ℝ) := by
          calc _ ≤ ∑ cp : Colour × Bool, (Kf cp * Real.sqrt (n : ℝ)) * Real.log 2 :=
                Finset.sum_le_sum fun cp _ => mul_le_mul_of_nonneg_right (hKfb cp n hn) (Real.log_nonneg (by norm_num))
            _ = Ktot * Real.sqrt (n : ℝ) := by
                dsimp only [Ktot]; rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        exact div_le_div_of_nonneg_right hle_sum (Nat.cast_nonneg n)
    exact walks_remove_element qHat μ F C hC hF hfac u B hB0 hB_bdd hB_card hB_lim
  · -- Case `i = 8`: acts ONLY on `rootAction` by adding `single 0 1`!
    let y0 : ℤ := rootSitePerm b⁻¹ 0
    let Rset : ∀ n, (Fin n → W9) → Finset ℤ := fun n w =>
      Finset.image (fun t : Fin n => rootSitePerm (finWalkPos w t.val) y0) Finset.univ
    let B : ∀ n : ℕ, (Fin n → W9) → ℝ := fun n w => ((Rset n w).card : ℝ) * Real.log 2
    have hB0 : ∀ n w, 0 ≤ B n w := fun n w => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    have hB_bdd : ∀ n, ∃ M : ℝ, ∀ w, B n w ≤ M := fun n =>
      ⟨(n : ℝ) * Real.log 2, fun w => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_image_le.trans (by simp))) (Real.log_nonneg (by norm_num))⟩
    have hB_card : ∀ n (w : Fin n → W9), ∃ S : Finset ModelGroup,
        (∀ v : Fin n → W9,
          (∀ t : Fin n, v t = w t ∨ (w t = 1 ∧ v t = u) ∨ (w t = u ∧ v t = 1)) →
          qHat (finWalkPos v n) ∈ S) ∧
        Real.log (S.card : ℝ) ≤ B n w := by
      intro n w
      let H := Subgroup.closure { g : ModelGroup | ∃ t : Fin n, g = qHat (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) }
      have hH_prop : ∀ g ∈ H, g.2.1 = 1 ∧ g.2.2 = 1 ∧
          ∀ f : ℤ →₀ ZMod 2, g.1 f = f + g.1 0 ∧ ∀ z, z ∉ Rset n w → g.1 0 z = 0 := by
        intro g hg
        refine Subgroup.closure_induction (p := fun g _ => g.2.1 = 1 ∧ g.2.2 = 1 ∧
            ∀ f : ℤ →₀ ZMod 2, g.1 f = f + g.1 0 ∧ ∀ z, z ∉ Rset n w → g.1 0 z = 0) ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨t, rfl⟩
          have ht8 : ∀ c p, tipAction c p (FreeInvolutions.gen 8) = 1 := fun c p => by
            ext f d; change tipGenFun c p 8 f d = f d
            cases c <;> simp [tipGenFun, tipSiteGenPerm, tipSiteGenFun]
          have ha8 : ∀ c p, attAction c p (FreeInvolutions.gen 8) = 1 := fun c p => by
            ext x; change attGenFun c p 8 x = x
            cases x <;> cases c <;> simp [attGenFun]
          refine ⟨by funext cp; simp [qHat, u, ht8], by funext cp; simp [qHat, u, ha8], fun f => ?_⟩
          set x := finWalkPos w t.val * b⁻¹
          have hx_site : rootSitePerm (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) = 1 := by
            have hs8 : rootSitePerm (FreeInvolutions.gen 8) = 1 := by
              ext z; change rootSiteGenFun 8 z = z; simp [rootSiteGenFun]
            simp [u, hs8]
          have hact : ∀ f', rootAction (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) f' =
              f' + Finsupp.single (rootSitePerm x 0) 1 := by
            intro f'
            ext z
            rw [rootAction_apply, hx_site, inv_one, Equiv.Perm.coe_one, id_eq, Finsupp.add_apply]
            congr 1
            have hrew : finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹ = x * FreeInvolutions.gen 8 * x⁻¹ := by
              dsimp only [x, u]; group
            rw [hrew, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            have h8app : ∀ g, rootAction (FreeInvolutions.gen 8) g = g + Finsupp.single 0 1 := fun g => by
              ext k; change rootGenFun 8 g k = _; simp [rootGenFun]
            rw [h8app, rootAction_apply, Finsupp.add_apply]
            have hzero : rootAction x (rootAction x⁻¹ 0) z = 0 := by
              rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
            rw [rootAction_apply] at hzero
            have hadd : rootAction x⁻¹ 0 ((rootSitePerm x)⁻¹ z) +
                Finsupp.single (0 : ℤ) (1 : ZMod 2) ((rootSitePerm x)⁻¹ z) + rootAction x 0 z =
                Finsupp.single (0 : ℤ) (1 : ZMod 2) ((rootSitePerm x)⁻¹ z) := by
              calc _ = (rootAction x⁻¹ 0 ((rootSitePerm x)⁻¹ z) + rootAction x 0 z) +
                    Finsupp.single (0 : ℤ) (1 : ZMod 2) ((rootSitePerm x)⁻¹ z) := by ring
                _ = _ := by rw [hzero, zero_add]
            rw [hadd]
            by_cases hz : z = rootSitePerm x 0
            · subst hz; rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]; simp
            · have hz' : (rootSitePerm x)⁻¹ z ≠ 0 := fun heq => hz (by
                have := congrArg (rootSitePerm x) heq; simpa using this)
              rw [Finsupp.single_eq_of_ne hz, Finsupp.single_eq_of_ne hz']
          have h0 : rootAction (finWalkPos w t.val * u * (finWalkPos w t.val)⁻¹) 0 =
              Finsupp.single (rootSitePerm x 0) 1 := by simpa using hact 0
          refine ⟨by change rootAction _ f = f + rootAction _ 0; rw [hact f, h0], fun z hz => ?_⟩
          change rootAction _ 0 z = 0
          rw [h0]
          have hne : z ≠ rootSitePerm x 0 := fun heq => hz (by
            refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
            simpa [x, y0, map_mul, Equiv.Perm.mul_apply] using heq.symm)
          exact Finsupp.single_eq_of_ne hne
        · exact ⟨rfl, rfl, fun _ => ⟨by simp, fun _ _ => rfl⟩⟩
        · rintro a b _ _ ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
          refine ⟨by simp [ha1, hb1], by simp [ha2, hb2], fun f => ?_⟩
          have hmul : ∀ f', (a * b).1 f' = f' + (b.1 0 + a.1 0) := fun f' => by
            simp only [Prod.fst_mul, Equiv.Perm.mul_apply]
            rw [(hb3 f').1, (ha3 _).1, add_assoc]
          have h0 : (a * b).1 0 = b.1 0 + a.1 0 := by simpa using hmul 0
          refine ⟨by rw [hmul f, h0], fun z hz => ?_⟩
          rw [h0, Finsupp.coe_add, Pi.add_apply, (hb3 0).2 z hz, (ha3 0).2 z hz, add_zero]
        · rintro a _ ⟨ha1, ha2, ha3⟩
          refine ⟨by simp [ha1], by simp [ha2], fun f => ?_⟩
          have hchar2 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> decide
          have hinv_f : ∀ f', (a⁻¹).1 f' = f' + a.1 0 := fun f' => by
            have h1 := (ha3 (f' + a.1 0)).1
            have h2 : f' + a.1 0 + a.1 0 = f' := by
              ext z; simp only [Finsupp.coe_add, Pi.add_apply, add_assoc, hchar2, add_zero]
            rw [h2] at h1
            have := congrArg (fun g => a.1⁻¹ g) h1
            simpa using this.symm
          have h0 : (a⁻¹).1 0 = a.1 0 := by simpa using hinv_f 0
          refine ⟨by rw [hinv_f f, h0], fun z hz => ?_⟩
          rw [h0]; exact (ha3 0).2 z hz
      let embed : ↥H → (↥(Rset n w) → ZMod 2) := fun g z => g.val.1 0 z.val
      have hinj : Function.Injective embed := by
        intro g₁ g₂ heq
        apply Subtype.ext
        have h1 := hH_prop g₁.val g₁.property
        have h2 := hH_prop g₂.val g₂.property
        apply Prod.ext
        · ext f z
          rw [(h1.2.2 f).1, (h2.2.2 f).1, Finsupp.add_apply, Finsupp.add_apply]
          congr 1
          by_cases hz : z ∈ Rset n w
          · exact congrFun heq ⟨z, hz⟩
          · exact ((h1.2.2 f).2 z hz).trans ((h2.2.2 f).2 z hz).symm
        · exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm)
      letI : Fintype ↥H := Fintype.ofInjective embed hinj
      let S : Finset ModelGroup := Finset.univ.image (fun g : ↥H => g.val * qHat (finWalkPos w n))
      refine ⟨S, ?_, ?_⟩
      · intro v hv
        have hmem := finWalkPos_flip_mem_closure qHat u n w v hv
        refine Finset.mem_image.mpr ⟨⟨qHat (finWalkPos v n) * (qHat (finWalkPos w n))⁻¹, hmem⟩,
          Finset.mem_univ _, by simp⟩
      · have hcardS : S.card ≤ Fintype.card (↥(Rset n w) → ZMod 2) :=
          Finset.card_image_le.trans (Fintype.card_le_of_injective embed hinj)
        have hcard_pow : (Fintype.card (↥(Rset n w) → ZMod 2) : ℝ) = (2 : ℝ) ^ (Rset n w).card := by
          simp [Fintype.card_fun, ZMod.card]
        have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
          refine Nat.cast_pos.mpr (Finset.card_pos.mpr ?_)
          exact ⟨qHat (finWalkPos w n), Finset.mem_image.mpr ⟨⟨1, Subgroup.one_mem H⟩, Finset.mem_univ _, by simp⟩⟩
        calc Real.log (S.card : ℝ)
            ≤ Real.log ((2 : ℝ) ^ (Rset n w).card) := by
              rw [← hcard_pow]; exact Real.log_le_log hS_pos (by exact_mod_cast hcardS)
          _ = B n w := Real.log_pow 2 _
    have hB_lim : Tendsto (fun n : ℕ =>
        (∫ ω, B n (fun t : Fin n => ω t.val) ∂(pathMeasure μ)) / (n : ℝ)) atTop (𝓝 0) := by
      obtain ⟨K, hK0, hKb⟩ := walks_range_root μ y0
      let Ktot : ℝ := K * Real.log 2
      have hsqrt_lim : Tendsto (fun n : ℕ => Ktot * Real.sqrt (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => Ktot * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            tendsto_natCast_atTop_atTop).const_mul Ktot
        refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
        dsimp only
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [Real.sqrt_eq_rpow]
        have : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_sub hn_pos]; norm_num
        rw [mul_div_assoc, this]
      refine squeeze_zero' (Eventually.of_forall fun n => ?_)
        (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩) hsqrt_lim
      · obtain ⟨M, hM⟩ := hB_bdd n
        rw [pathMeasure_integral_fin (B n) (hB0 n) M hM]
        exact div_nonneg (tsum_nonneg fun w => mul_nonneg (probN_nonneg μ n w) (hB0 n w)) (Nat.cast_nonneg n)
      · obtain ⟨M, hM⟩ := hB_bdd n
        rw [pathMeasure_integral_fin (B n) (hB0 n) M hM]
        have hrew : (∑' w : Fin n → W9, probN μ n w * B n w) =
            (∫ ω, ((Finset.image (fun t : Fin n => rootSitePerm (walkPos ω t.val) y0) Finset.univ).card : ℝ) ∂(pathMeasure μ)) * Real.log 2 := by
          have h1 : (fun w : Fin n → W9 => probN μ n w * B n w) =
              fun w => (probN μ n w * ((Rset n w).card : ℝ)) * Real.log 2 := by funext w; dsimp only [B]; ring
          rw [h1, tsum_mul_right, ← pathMeasure_integral_fin (fun w => ((Rset n w).card : ℝ)) (fun _ => Nat.cast_nonneg _) (n : ℝ)
            (fun w => by exact_mod_cast (Finset.card_image_le.trans (by simp)))]
          congr 1; congr 1; funext ω; congr 2; ext z; simp only [Rset, Finset.mem_image, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by rw [finWalkPos_eq_walkPos ω t.val t.isLt.le]⟩
        rw [hrew]
        exact div_le_div_of_nonneg_right
          (by calc _ ≤ (K * Real.sqrt (n : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right (hKb n hn) (Real.log_nonneg (by norm_num))
            _ = Ktot * Real.sqrt (n : ℝ) := by dsimp only [Ktot]; ring)
          (Nat.cast_nonneg n)
    exact walks_remove_element qHat μ F C hC hF hfac u B hB0 hB_bdd hB_card hB_lim

end LiouvilleRegularCovers
