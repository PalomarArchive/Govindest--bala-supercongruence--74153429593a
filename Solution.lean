module

public import Mathlib

public section

/-!
# Bala's generalized prime-power supercongruence

Mathematical sources include Morita's log-gamma expansion (1975),
Robert–Zuber (1995), Aidagulov–Alekseyev (2016/2018), and Bajaj's
universal quotient lemma (2026). This finite-ring formalization builds
on LeftToSolve PR #55834. See NOVELTY_AUDIT.md for precise implications.
-/

open scoped BigOperators

namespace Bala

private theorem prod_quad {R : Type*} [CommRing R] {α : Type*}
    (s : Finset α) (f : α → R) (x : R) (hx : x ^ 3 = 0) :
    2 * (∏ i ∈ s, (1 + x * f i)) =
      2 + 2 * x * (∑ i ∈ s, f i) +
        x ^ 2 * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [← mul_assoc, mul_comm (2 : R), mul_assoc, ih]
    linear_combination (f a * ((∑ i ∈ s, f i)^2 - ∑ i ∈ s, f i ^ 2)) * hx

private theorem mul_pow_eq_zero {p a m r : ℕ} [NeZero (p^m)] (hr : r ≤ m)
    (h : m ≤ a + r) (z : ZMod (p^m))
    (hz : ZMod.castHom (pow_dvd_pow p hr) (ZMod (p^r)) z = 0) :
    (p : ZMod (p^m)) ^ a * z = 0 := by
  have hv : (z.val : ZMod (p^m)) = z := by simp [ZMod.natCast_val]
  rw [← hv, map_natCast, ZMod.natCast_eq_zero_iff] at hz
  rw [← hv, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  apply (pow_dvd_pow p h).trans
  rw [pow_add]
  exact Nat.mul_dvd_mul_left _ hz

private theorem cast_pow_zero {p m a : ℕ} (h : m ≤ a) :
    (p : ZMod (p^m)) ^ a = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow _ h

private theorem zmod_hom_inv {m n : ℕ} (h : n ∣ m) (a : ZMod m) (ha : IsUnit a) :
    ZMod.castHom h (ZMod n) a⁻¹ = (ZMod.castHom h (ZMod n) a)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_mul, ZMod.mul_inv_of_unit _ ha, map_one]

private theorem sum_unit_pow_zero {q j : ℕ} [NeZero q] (c : (ZMod q)ˣ)
    (h : IsUnit (1 - (↑c : ZMod q)^j)) :
    (∑ i : (ZMod q)ˣ, (↑i : ZMod q)^j) = 0 := by
  classical
  have he : (∑ i : (ZMod q)ˣ, (↑(c * i) : ZMod q)^j) =
      ∑ i : (ZMod q)ˣ, (↑i : ZMod q)^j := by
    exact Equiv.sum_comp (Equiv.mulLeft c) (fun i : (ZMod q)ˣ => (↑i : ZMod q)^j)
  simp only [Units.val_mul, mul_pow, ← Finset.mul_sum] at he
  apply h.mul_left_cancel
  rw [mul_zero, sub_mul, one_mul, he, sub_self]

private theorem small_nondiv {p a : ℕ} (h0 : 0 < a) (h : a < p) : ¬ p ∣ a :=
  fun hd => (not_le_of_gt h) (Nat.le_of_dvd h0 hd)

private theorem sum_inv_pow_zero {p r j : ℕ} [NeZero (p^r)] (hp : p.Prime)
    (hr : 0 < r) (h2 : 2 < p) (hj : ¬p ∣ 2^j-1) :
    (∑ i : (ZMod (p^r))ˣ, (↑i⁻¹ : ZMod (p^r)) ^ j) = 0 := by
  have hc := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr (small_nondiv (by decide) h2)
  let c : (ZMod (p^r))ˣ := hc.unit
  have he : (↑c : ZMod (p^r)) = 2 := hc.unit_spec
  have hu : IsUnit (1 - (↑c : ZMod (p^r))^j) := by
    have hb := ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hj).neg
    rw [Nat.cast_sub (Nat.one_le_pow j 2 (by decide))] at hb
    simpa [he, Nat.cast_pow, neg_sub] using hb
  change (∑ i, (↑((Equiv.inv ((ZMod (p^r))ˣ)) i) : ZMod (p^r))^j) = 0
  rw [Equiv.sum_comp (Equiv.inv ((ZMod (p^r))ˣ)) (fun i => (↑i : ZMod (p^r))^j)]
  exact sum_unit_pow_zero c hu

section Modular

variable {p r m : ℕ} [NeZero (p^r)] [NeZero (p^m)]

private def rep (i : (ZMod (p^r))ˣ) : ℕ := (↑i : ZMod (p^r)).val

private theorem rep_lt (i : (ZMod (p^r))ˣ) : rep i < p^r := ZMod.val_lt _

private theorem rep_not_dvd (hp : p.Prime) (hr : 0 < r) (i : (ZMod (p^r))ˣ) :
    ¬ p ∣ rep i := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mp
  simp [rep, ZMod.natCast_val, i.isUnit]

private theorem rep_neg (hp : p.Prime) (hr : 0 < r) (i : (ZMod (p^r))ˣ) :
    rep (-i) = p^r - rep i := by
  have hi : (↑i : ZMod (p^r)) ≠ 0 := by
    intro hz
    exact rep_not_dvd hp hr i (by simp [rep, hz])
  have : NeZero (↑i : ZMod (p^r)) := ⟨hi⟩
  simp only [rep, Units.val_neg, ZMod.val_neg_of_ne_zero]

private def lift (i : (ZMod (p^r))ˣ) : ZMod (p^m) := rep i

private def Q (p r m : ℕ) : ZMod (p^m) := (p : ZMod (p^m)) ^ r

omit [NeZero (p^m)] in
private theorem lift_unit (hp : p.Prime) (hr : 0 < r) (hm : 0 < m)
    (i : (ZMod (p^r))ˣ) : IsUnit (lift i : ZMod (p^m)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).mpr (rep_not_dvd hp hr i)

omit [NeZero (p^m)] in
private theorem lift_add_neg (hp : p.Prime) (hr : 0 < r) (i : (ZMod (p^r))ˣ) :
    lift i + lift (-i) = Q p r m := by
  rw [lift, lift, Q, ← Nat.cast_pow, ← Nat.cast_add, rep_neg hp hr]
  congr 1
  have := rep_lt i
  omega

private def D (i : (ZMod (p^r))ˣ) : ZMod (p^m) := (lift i * lift (-i))⁻¹

omit [NeZero (p^m)] in
private theorem red_lift (hrm : r ≤ m) (i : (ZMod (p^r))ˣ) :
    ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) (lift i : ZMod (p^m)) = ↑i := by
  simp [lift, rep, ZMod.natCast_val]

omit [NeZero (p^m)] in
private theorem red_D (hp : p.Prime) (hr : 0 < r) (hm : 0 < m) (hrm : r ≤ m)
    (i : (ZMod (p^r))ˣ) :
    ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) (D i : ZMod (p^m)) =
      -((↑i⁻¹ : ZMod (p^r))^2) := by
  rw [D, zmod_hom_inv _ _ ((lift_unit hp hr hm i).mul (lift_unit hp hr hm (-i)))]
  rw [map_mul, red_lift hrm i, red_lift hrm (-i), Units.val_neg]
  apply ZMod.inv_eq_of_mul_eq_one
  calc
    _ = ((↑i : ZMod (p^r)) * ↑i⁻¹)^2 := by ring
    _ = 1 := by simp

omit [NeZero (p^m)] in
private theorem red_sum_D (hp : p.Prime) (h5 : 5 ≤ p) (hr : 0 < r) (hm : 0 < m)
    (hrm : r ≤ m) :
    ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) (∑ i : (ZMod (p^r))ˣ, (D i : ZMod (p^m))) = 0 := by
  rw [map_sum]
  simp_rw [red_D hp hr hm hrm]
  rw [Finset.sum_neg_distrib, sum_inv_pow_zero hp hr (by omega) (j:=2), neg_zero]
  exact small_nondiv (by decide) (by omega)

private def B (p r m b : ℕ) [NeZero (p^r)] : ZMod (p^m) :=
  ∏ i : (ZMod (p^r))ˣ, (1 + (b : ZMod (p^m)) * Q p r m * (lift i)⁻¹)

omit [NeZero (p^m)] in
private theorem pairing (hp : p.Prime) (hr : 0 < r) (hm : 0 < m) (b : ℕ) :
    B p r m b ^ 2 = ∏ i : (ZMod (p^r))ˣ, (1 + ((b*(b+1) : ℕ) : ZMod (p^m)) * Q p r m ^ 2 * D i) := by
  classical
  let f : (ZMod (p^r))ˣ → ZMod (p^m) := fun i =>
    1 + (b : ZMod (p^m)) * Q p r m * (lift i)⁻¹
  have hf : (∏ i, f (-i)) = ∏ i, f i := Equiv.prod_comp (Equiv.neg ((ZMod (p^r))ˣ)) f
  change (∏ i, f i)^2 = _
  calc
    _ = (∏ i, f i) * (∏ i, f (-i)) := by rw [hf, pow_two]
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      let z : ZMod (p^m) := lift i
      let w : ZMod (p^m) := lift (-i)
      have hz := lift_unit (m := m) hp hr hm i
      have hw := lift_unit (m := m) hp hr hm (-i)
      have h1 : z⁻¹ * z = 1 := ZMod.inv_mul_of_unit _ hz
      have h2 : w⁻¹ * w = 1 := ZMod.inv_mul_of_unit _ hw
      have h3 : (z*w)⁻¹ * (z*w) = 1 := ZMod.inv_mul_of_unit _ (hz.mul hw)
      have h4 : z + w = Q p r m := lift_add_neg hp hr i
      apply (hz.mul hw).mul_right_cancel
      change (1 + (b : ZMod (p^m)) * Q p r m * z⁻¹) *
        (1 + (b : ZMod (p^m)) * Q p r m * w⁻¹) * (z*w) =
        (1 + ((b*(b+1) : ℕ) : ZMod (p^m))*Q p r m^2*(z*w)⁻¹) * (z*w)
      push_cast
      calc
        _ = ((1 + (b : ZMod (p^m)) * Q p r m * z⁻¹)*z) *
            ((1 + (b : ZMod (p^m)) * Q p r m * w⁻¹)*w) := by ring
        _ = (z + (b : ZMod (p^m))*Q p r m) * (w + b*Q p r m) := by
          have hz' : (1 + (b : ZMod (p^m))*Q p r m*z⁻¹)*z =
              z+(b : ZMod (p^m))*Q p r m := by
            rw [add_mul, one_mul, mul_assoc, h1, mul_one]
          have hw' : (1 + (b : ZMod (p^m))*Q p r m*w⁻¹)*w =
              w+(b : ZMod (p^m))*Q p r m := by
            rw [add_mul, one_mul, mul_assoc, h2, mul_one]
          rw [hz',hw']
        _ = _ := by
          linear_combination
            (b : ZMod (p^m))*Q p r m * h4 -
            (b : ZMod (p^m))*(b+1)*Q p r m^2 * h3


private def primeRed (p m : ℕ) (hm : 0 < m) : ZMod (p^m) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hm.ne') _

omit [NeZero (p^m)] in
/-- Each unit modulo `p` has `p^(r-1)` unit lifts modulo `p^r`. -/
private theorem sum_reduced_units_zero (hp : p.Prime) (hr : 2 ≤ r)
    (g : (ZMod p)ˣ → ZMod p) :
    (∑ i : (ZMod (p^r))ˣ, g (ZMod.unitsMap (dvd_pow_self p (by omega : r ≠ 0)) i)) = 0 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let f : (ZMod (p^r))ˣ →* (ZMod p)ˣ := ZMod.unitsMap (dvd_pow_self p (by omega : r ≠ 0))
  have hf : Function.Surjective f := ZMod.unitsMap_surjective _
  have hc := f.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top,
    Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient, Nat.totient_prime hp,
    Nat.card_eq_fintype_card (α := (ZMod (p^r))ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega)] at hc
  have hk : Nat.card f.ker = p^(r-1) := Nat.eq_of_mul_eq_mul_right (by have := hp.two_le; omega) hc
  change (∑ i : (ZMod (p^r))ˣ, g (f i)) = 0
  rw [← Fintype.sum_fiberwise f (fun i => g (f i))]
  apply Finset.sum_eq_zero
  intro j _
  have hcard : Fintype.card {i : (ZMod (p^r))ˣ // f i = j} = p^(r-1) := by
    rw [← Nat.card_eq_fintype_card, ← hk]
    exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hf j)
  have hconst : (∑ i : {i : (ZMod (p^r))ˣ // f i = j}, g (f i)) =
      ∑ _i : {i : (ZMod (p^r))ˣ // f i = j}, g j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [i.property]
  rw [hconst, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
    ZMod.natCast_self, zero_pow (by omega), zero_mul]

omit [NeZero (p^m)] in
private theorem primeRed_sum_D_sq (hp : p.Prime) (hr : 2 ≤ r) (hm : 0 < m) (hrm : r ≤ m) :
    primeRed p m hm (∑ i : (ZMod (p^r))ˣ, (D i : ZMod (p^m))^2) = 0 := by
  let g : ZMod (p^r) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) _
  let g' : ZMod (p^m) →+* ZMod (p^r) := ZMod.castHom (pow_dvd_pow p hrm) _
  have hcomp : primeRed p m hm = g.comp g' := by
    simp only [g, g', primeRed, ZMod.castHom_comp]
  have hred : g' (∑ i : (ZMod (p^r))ˣ, (D i : ZMod (p^m))^2) =
      ∑ i : (ZMod (p^r))ˣ, (↑i⁻¹ : ZMod (p^r))^4 := by
    simp only [g', map_sum, map_pow]
    simp_rw [red_D hp (by omega) hm hrm, neg_sq, ← pow_mul]
  rw [hcomp, RingHom.comp_apply, hred, map_sum]
  simp only [map_pow, g]
  exact sum_reduced_units_zero hp hr (fun i => (↑i⁻¹ : ZMod p)^4)

omit [NeZero (p^m)] in
private theorem primeRed_sum_D (hp : p.Prime) (h5 : 5 ≤ p) (hr : 0 < r)
    (hm : 0 < m) (hrm : r ≤ m) :
    primeRed p m hm (∑ i : (ZMod (p^r))ˣ, (D i : ZMod (p^m))) = 0 := by
  let g : ZMod (p^r) →+* ZMod p := ZMod.castHom (dvd_pow_self p hr.ne') _
  let g' : ZMod (p^m) →+* ZMod (p^r) := ZMod.castHom (pow_dvd_pow p hrm) _
  have hcomp : primeRed p m hm = g.comp g' := by
    simp only [g, g', primeRed, ZMod.castHom_comp]
  rw [hcomp, RingHom.comp_apply]
  change g (ZMod.castHom (pow_dvd_pow p hrm) _
    (∑ i : (ZMod (p^r))ˣ, (D i : ZMod (p^m)))) = 0
  rw [red_sum_D hp h5 hr hm hrm, map_zero]

omit [NeZero (p^r)] in
private theorem mul_pow_eq_zero_prime {a : ℕ} (hm : 0 < m) (h : m ≤ a+1)
    (z : ZMod (p^m)) (hz : primeRed p m hm z = 0) : (p : ZMod (p^m)) ^ a * z = 0 := by
  have hv : (z.val : ZMod (p^m)) = z := by simp [ZMod.natCast_val]
  rw [← hv, map_natCast, ZMod.natCast_eq_zero_iff] at hz
  rw [← hv, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  apply (pow_dvd_pow p h).trans
  rw [pow_succ]
  exact Nat.mul_dvd_mul_left _ hz

private theorem unit_of_primeRed (hp : p.Prime) (hm : 0 < m) (v : ZMod (p^m))
    (hv : primeRed p m hm v ≠ 0) : IsUnit v := by
  have hc : (v.val : ZMod (p^m)) = v := by simp [ZMod.natCast_val]
  rw [← hc]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).mpr
  intro hd
  apply hv
  rw [← hc, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

omit [NeZero (p^r)] [NeZero (p^m)] in
private theorem primeRed_Q (hr : 0 < r) (hm : 0 < m) :
    primeRed p m hm (Q p r m) = 0 := by
  simp [Q, zero_pow hr.ne']

omit [NeZero (p^m)] in
private theorem primeRed_B (hr : 0 < r) (hm : 0 < m) (b : ℕ) :
    primeRed p m hm (B p r m b) = 1 := by
  simp [B, map_prod, primeRed_Q hr hm]

private theorem root_unique (hp : p.Prime) (h5 : 5 ≤ p) (hm : 0 < m)
    (v w : ZMod (p^m)) (hv : primeRed p m hm v = 1) (hw : primeRed p m hm w = 1)
    (he : v^2 = w^2) : v = w := by
  have hu : IsUnit (v+w) := unit_of_primeRed hp hm _ (by
    rw [map_add, hv, hw, one_add_one_eq_two]
    intro he
    exact small_nondiv (a := 2) (by decide) (by omega)
      ((ZMod.natCast_eq_zero_iff 2 p).mp he))
  apply hu.mul_right_cancel
  linear_combination he

private def T (p r m : ℕ) [NeZero (p^r)] : ZMod (p^m) :=
  Q p r m ^ 2 * ∑ i : (ZMod (p^r))ˣ, D i

omit [NeZero (p^m)] in
private theorem primeRed_T (hr : 0 < r) (hm : 0 < m) :
    primeRed p m hm (T p r m) = 0 := by
  simp [T, primeRed_Q hr hm]

private theorem linear_block (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : 0 < r) (hrm : r ≤ m) (hm6 : m ≤ 6*r)
    (hsmall : m ≤ 4*r ∨ (2 ≤ r ∧ m ≤ 4*r+1)) (b t : ℕ) (hbt : b*(b+1) = 2*t) :
    B p r m b = 1 + (t : ZMod (p^m))*T p r m := by
  have hm : 0 < m := by omega
  let R := ZMod (p^m)
  let s₁ : R := ∑ i : (ZMod (p^r))ˣ, D i
  let s₂ : R := ∑ i : (ZMod (p^r))ˣ, (D i : R)^2
  let x : R := ((b*(b+1) : ℕ) : R)*Q p r m^2
  have hx : x^3 = 0 := by
    have hz : Q p r m ^ 6 = 0 := by
      rw [Q, ← pow_mul]
      exact cast_pow_zero (by omega)
    dsimp [x]
    rw [mul_pow, ← pow_mul]
    norm_num [hz]
  have he4 : x^2 = (((b*(b+1) : ℕ) : R)^2) * (p : R)^(4*r) := by
    dsimp [x, Q]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [show r*(2*2) = 4*r by omega]
  have hred : ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) s₁ = 0 :=
    red_sum_D hp h5 hr hm hrm
  have hquad : x^2*(s₁^2-s₂) = 0 := by
    rw [he4, mul_assoc]
    rcases hsmall with h4 | ⟨hr2,h4r⟩
    · rw [cast_pow_zero h4, zero_mul, mul_zero]
    · have hzero := mul_pow_eq_zero_prime hm (a := 4*r) h4r (s₁^2-s₂) (by
        rw [map_sub, map_pow, primeRed_sum_D hp h5 hr hm hrm,
          primeRed_sum_D_sq hp hr2 hm hrm]
        simp)
      rw [hzero, mul_zero]
  have hT : T p r m ^ 2 = 0 := by
    change (Q p r m^2*s₁)^2 = 0
    rw [mul_pow, Q, ← pow_mul, ← pow_mul]
    have hzero := mul_pow_eq_zero hrm (a := r*(2*2)) (by rcases hsmall with hh | ⟨_,hh⟩ <;> omega : m ≤ r*(2*2)+r) (s₁^2) (by
      rw [map_pow, hred]; simp)
    exact hzero
  apply root_unique hp h5 hm _ _ (primeRed_B hr hm b)
  · simp [primeRed_T hr hm]
  · have he := prod_quad Finset.univ (D (p := p) (r := r) (m := m)) x hx
    change 2 * (∏ i : (ZMod (p^r))ˣ, (1 + x*D i)) =
      2 + 2*x*s₁ + x^2*(s₁^2-s₂) at he
    rw [hquad, add_zero, ← pairing hp hr hm b] at he
    have hu : IsUnit (2 : R) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp hm).mpr
        (small_nondiv (a := 2) (by decide) (by omega))
    apply hu.mul_left_cancel
    rw [he]
    have hx' : x*s₁ = 2*(t : R)*T p r m := by
      dsimp [x, T, s₁]
      rw [hbt, Nat.cast_mul]
      ring
    have hxe : 2*x*s₁ = 2*(2*(t : R)*T p r m) := by rw [mul_assoc, hx']
    rw [hxe]
    linear_combination -(2 : R)*(t : R)^2 * hT

private theorem B_mod_cube (hp : p.Prime) (h5 : 5 ≤ p) (hr : 0 < r) (b : ℕ)
    [NeZero (p^3)] : B p r 3 b = 1 := by
  have hm : 0 < (3 : ℕ) := by decide
  by_cases h : r = 1
  · subst r
    have hbt : 2 ∣ b*(b+1) := by
      by_cases hb : b % 2 = 0
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hb) _
      · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
    obtain ⟨t,ht⟩ := hbt
    rw [linear_block hp h5 hr (by decide) (by decide) (Or.inl (by decide)) b t ht]
    have hv : T p 1 3 = 0 := by
      change Q p 1 3 ^ 2 * _ = 0
      rw [Q, ← pow_mul]
      exact mul_pow_eq_zero (by decide : 1 ≤ 3) (by decide : 3 ≤ 1*2+1) _ (red_sum_D hp h5 hr hm (by decide))
    rw [hv,mul_zero,add_zero]
  · apply root_unique hp h5 hm _ _ (primeRed_B hr hm b) (map_one _)
    rw [pairing hp hr hm b]
    have hz : Q p r 3 ^ 2 = 0 := by
      rw [Q, ← pow_mul]
      exact cast_pow_zero (by omega)
    simp [hz]

def rawBlock (p q b : ℕ) : ℕ :=
  ∏ i ∈ (Finset.Icc 1 q).filter (fun i => ¬p ∣ i), (b*q+i)

private theorem rep_product {R : Type*} [CommMonoid R] (hp : p.Prime) (hr : 0 < r)
    (g : ℕ → R) :
    (∏ i : (ZMod (p^r))ˣ, g (rep i)) =
      ∏ j ∈ (Finset.Icc 1 (p^r)).filter (fun j => ¬p ∣ j), g j := by
  classical
  apply Finset.prod_bij (fun i _ => rep i)
  · intro i _
    have h := rep_not_dvd hp hr i
    have hpos : 0 < rep i := by
      by_contra! hn
      apply h
      simp [show rep i = 0 by omega]
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpos, (rep_lt i).le⟩, h⟩
  · intro i _ j _ he
    apply Units.ext
    have hc := congrArg (fun k : ℕ => (k : ZMod (p^r))) he
    simpa [rep, ZMod.natCast_val] using hc
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hlt : j < p^r := by
      refine lt_of_le_of_ne hj.1.2 ?_
      intro he
      exact hj.2 (he ▸ dvd_pow_self p hr.ne')
    let v : IsUnit (j : ZMod (p^r)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hj.2
    refine ⟨v.unit, Finset.mem_univ _, ?_⟩
    rw [rep, v.unit_spec, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · intro i _
    rfl

omit [NeZero (p^m)] in
private theorem rawBlock_eq (hp : p.Prime) (hr : 0 < r) (hm : 0 < m) (b : ℕ) :
    (rawBlock p (p^r) b : ZMod (p^m)) =
      (rawBlock p (p^r) 0 : ZMod (p^m)) * B p r m b := by
  rw [rawBlock, rawBlock, Nat.cast_prod, Nat.cast_prod]
  rw [← rep_product hp hr, ← rep_product hp hr]
  rw [B, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h : lift i * (lift i)⁻¹ = (1 : ZMod (p^m)) :=
    ZMod.mul_inv_of_unit _ (lift_unit hp hr hm i)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, zero_mul, zero_add]
  change (b : ZMod (p^m)) * Q p r m + lift i =
    lift i * (1 + (b : ZMod (p^m)) * Q p r m * (lift i)⁻¹)
  calc
    _ = lift i + ((b : ZMod (p^m)) * Q p r m)*(lift i * (lift i)⁻¹) := by rw [h]; ring
    _ = _ := by ring

end Modular

theorem block_low {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (r b : ℕ) (hr : 0 < r) :
    (rawBlock p (p^r) b : ZMod (p^3)) = (rawBlock p (p^r) 0 : ZMod (p^3)) := by
  have : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [rawBlock_eq hp hr (m := 3) (by decide) b, B_mod_cube hp h5 hr b, mul_one]

theorem unitBlock_general {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (r : ℕ) (hr : 2 ≤ r) :
    ∃ t : ZMod (p^(3*r+3)), (((p^3 : ℕ) : ZMod (p^(3*r+3))) * t = 0) ∧ t*t = 0 ∧
    ∀ b : ℕ, (rawBlock p (p^r) b : ZMod (p^(3*r+3))) =
      (rawBlock p (p^r) 0 : ZMod (p^(3*r+3))) *
        (1+((b*(b+1)/2 : ℕ) : ZMod (p^(3*r+3)))*t) := by
  let m := 3*r+3
  have : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpos : 0 < r := by omega
  have hm : 0 < m := by dsimp [m]; omega
  have hrm : r ≤ m := by dsimp [m]; omega
  have hm6 : m ≤ 6*r := by dsimp [m]; omega
  have hsmall : m ≤ 4*r ∨ (2 ≤ r ∧ m ≤ 4*r+1) := by
    dsimp [m]
    omega
  refine ⟨T p r m, ?_, ?_, ?_⟩
  · change ((p^3 : ℕ) : ZMod (p^m)) * (Q p r m ^ 2 * _) = 0
    rw [Nat.cast_pow, ← mul_assoc, Q, ← pow_mul, ← pow_add]
    exact mul_pow_eq_zero hrm (by dsimp [m]; omega) _ (red_sum_D hp h5 hpos hm hrm)
  · rw [← pow_two]
    change (Q p r m ^ 2 * _) ^ 2 = 0
    rw [mul_pow, Q, ← pow_mul, ← pow_mul]
    apply mul_pow_eq_zero hrm (by dsimp [m]; omega)
    rw [map_pow, red_sum_D hp h5 hpos hm hrm]
    simp
  · intro b
    have hbt : 2 ∣ b*(b+1) := by
      by_cases hb : b % 2 = 0
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hb) _
      · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
    have ht : b*(b+1) = 2*(b*(b+1)/2) := (Nat.mul_div_cancel' hbt).symm
    rw [rawBlock_eq hp hpos hm b, linear_block hp h5 hpos hrm hm6 hsmall b _ ht]


end Bala

namespace BalaGeneral

/-- The binomial coefficient with upper index in ℤ and lower index in ℕ. -/
@[expose] def scaledChoose (a : ℤ) (b n : ℕ) : ℤ :=
  Ring.choose (a * (n : ℤ)) (b * n)

@[simp]
theorem scaledChoose_natCast (a b n : ℕ) :
    scaledChoose a b n = (Nat.choose (a*n) (b*n) : ℤ) := by
  unfold scaledChoose
  rw [← Nat.cast_mul, Ring.choose_natCast]

/-- Iterate the adjacent precision at the first three powers of p. -/
theorem lower_of_adjacent (p : ℕ) (adjacent : ∀ (a : ℤ) (b r : ℕ),
    scaledChoose a b (p^(r+1)) ≡ scaledChoose a b (p^r) [ZMOD (p : ℤ)^3])
    (a : ℤ) (b r : ℕ) : scaledChoose a b (p^r) ≡ Ring.choose a b [ZMOD (p : ℤ)^3] := by
  induction r with
  | zero => simp [scaledChoose]
  | succ r ih => exact (adjacent a b r).trans ih

/-- Peter Bala's generalized supercongruence family. -/
@[expose] def bala (m : ℤ) (k n : ℕ) : ℤ :=
  scaledChoose (m + 2) (k + 1) n -
    Ring.choose m k * scaledChoose (m + 2) 1 n

/-- The parameter-dependent coefficient of the first nonzero quotient term. -/
@[expose] def cubic (a : ℤ) (b : ℕ) : ℤ :=
  a * (b : ℤ) * (a - (b : ℤ))

private lemma choose_succ_mul (a : ℤ) (k : ℕ) :
    ((k + 1 : ℕ) : ℤ) * Ring.choose a (k + 1) =
      a * Ring.choose (a - 1) k := by
  have h := Ring.choose_smul_choose a (Nat.le_add_left 1 k : 1 ≤ k + 1)
  simpa only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
    Nat.add_sub_cancel, Nat.cast_one] using h

lemma choose_mul_sub (a : ℤ) (k : ℕ) :
    (a - (k : ℤ)) * Ring.choose a k = a * Ring.choose (a - 1) k := by
  rw [← choose_succ_mul]
  have h := congrArg (Polynomial.eval a) (descPochhammer_succ_right (R := ℤ) k)
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast] at h
  simp only [Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul] at h
  rw [Nat.factorial_succ, Nat.cast_mul] at h
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℤ) ≠ 0)
  linear_combination -h

/-- The signed factorial identity cancels the common cubic quotient term. -/
theorem balanced (a : ℤ) (k : ℕ) :
    Ring.choose a (k + 1) * cubic a (k + 1) =
      Ring.choose (a - 2) k * Ring.choose a 1 * cubic a 1 := by
  unfold cubic
  simp only [Nat.cast_one, Ring.choose_one_right]
  calc
    _ = a * (a - ((k + 1 : ℕ) : ℤ)) *
        (((k + 1 : ℕ) : ℤ) * Ring.choose a (k + 1)) := by ring
    _ = a * a * ((a - 1 - (k : ℤ)) * Ring.choose (a - 1) k) := by
      rw [choose_succ_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ = a * a * ((a - 1) * Ring.choose (a - 1 - 1) k) := by
      rw [choose_mul_sub]
    _ = _ := by
      rw [show a - 1 - 1 = a - 2 by ring]
      ring

private lemma sign_scale_odd (b q : ℕ) (hq : Odd q) :
    Int.negOnePow ((b*q : ℕ) : ℤ) = Int.negOnePow (b : ℤ) := by
  rw [Int.negOnePow_eq_iff]
  obtain ⟨j, hj⟩ := hq
  refine ⟨(b : ℤ)*(j : ℤ), ?_⟩
  rw [hj]
  push_cast
  ring

/-- Exact signed-index transfer with no divisions or residue-ring cancellation. -/
lemma signed_proxy (a b q : ℕ) (hq : Odd q) :
    ((a+b : ℕ) : ℤ) * scaledChoose (-(a : ℤ)) b q =
      ((b : ℤ).negOnePow : ℤ) * (a : ℤ) * scaledChoose ((a+b : ℕ) : ℤ) b q := by
  unfold scaledChoose
  rw [neg_mul, Ring.choose_neg, sign_scale_odd b q hq, Units.smul_def, zsmul_eq_mul]
  push_cast
  rw [show (a : ℤ)*q+(b : ℤ)*q-1 = ((a : ℤ)+b)*q-1 by ring]
  have h := choose_mul_sub (((a : ℤ) + b) * q) (b*q)
  push_cast at h
  rw [show ((a : ℤ)+b)*q-(b : ℤ)*q = (a : ℤ)*q by ring] at h
  have hq0 : 0 < q := by
    obtain ⟨j, hj⟩ := hq
    omega
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq0) : (q : ℤ) ≠ 0)
  linear_combination -((b : ℤ).negOnePow : ℤ) * h

/-- A positive-top unit-block identity transfers to the negative upper index in ℤ. -/
theorem signed_block_transfer (a b q Q : ℕ) (ha : 0 < a) (hq : Odd q) (hQ : Odd Q)
    (u v : ℤ) (h : scaledChoose ((a+b : ℕ) : ℤ) b q * u =
      scaledChoose ((a+b : ℕ) : ℤ) b Q * v) :
    scaledChoose (-(a : ℤ)) b q * u = scaledChoose (-(a : ℤ)) b Q * v := by
  apply mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (by omega : a+b ≠ 0) : ((a+b : ℕ) : ℤ) ≠ 0)
  linear_combination u * signed_proxy a b q hq - v * signed_proxy a b Q hQ
    + (((b : ℤ).negOnePow : ℤ) * (a : ℤ)) * h

private lemma transfer {p M : ℕ} (c : ZMod M) (hc : (p : ZMod M)^3 * c = 0)
    {x y : ℤ} (h : x ≡ y [ZMOD (p : ℤ)^3]) :
    c * (x : ZMod M) = c * (y : ZMod M) := by
  obtain ⟨z, hz⟩ := h.symm.dvd
  apply sub_eq_zero.mp
  rw [← mul_sub, ← Int.cast_sub, hz, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  calc
    _ = ((p : ZMod M)^3 * c) * (z : ZMod M) := by ring
    _ = 0 := by rw [hc, zero_mul]

/-- An adjacent cubic quotient term annihilated by p³ implies Bala's congruence. -/
theorem bala_of_expansion {p r : ℕ} (c : ZMod (p^(3*r+3)))
    (hc : (p : ZMod (p^(3*r+3)))^3 * c = 0)
    (step : ∀ (a : ℤ) (b : ℕ),
      (scaledChoose a b (p^r) : ZMod (p^(3*r+3))) =
        (scaledChoose a b (p^(r-1)) : ZMod (p^(3*r+3))) *
          (1 + c * (cubic a b : ZMod (p^(3*r+3)))))
    (lower : ∀ (a : ℤ) (b : ℕ),
      scaledChoose a b (p^(r-1)) ≡ Ring.choose a b [ZMOD (p : ℤ)^3])
    (m : ℤ) (k : ℕ) :
    bala m k (p^r) ≡ bala m k (p^(r-1)) [ZMOD (p : ℤ)^(3*r+3)] := by
  let R := ZMod (p^(3*r+3))
  have h₁ := transfer c hc (lower (m + 2) (k + 1))
  have h₂ := transfer c hc (lower (m + 2) 1)
  have hid := congrArg (Int.castRingHom (ZMod (p^(3*r+3)))) (balanced (m + 2) k)
  simp only [map_mul, show m + 2 - 2 = m by ring] at hid
  change ((Ring.choose (m+2) (k+1) : ℤ) : R) * (cubic (m+2) (k+1) : R) =
    ((Ring.choose m k : ℤ) : R) * ((Ring.choose (m+2) 1 : ℤ) : R) *
      (cubic (m+2) 1 : R) at hid
  rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff]
  simp only [bala, Int.cast_sub, Int.cast_mul]
  rw [step (m + 2) (k + 1), step (m + 2) 1]
  linear_combination (cubic (m + 2) (k + 1) : R) * h₁
    - ((Ring.choose m k : ℤ) : R) * (cubic (m + 2) 1 : R) * h₂ + c * hid

end BalaGeneral

open scoped BigOperators

namespace BalaDomain

theorem neg_choose_proxy (c b : ℕ) (hc : 0 < c) :
    ((c + b : ℕ) : ℤ) * Ring.choose (- (c : ℤ)) b =
      (-1 : ℤ)^b * (c : ℤ) * ((c + b).choose b : ℤ) := by
  have h := Nat.choose_mul_succ_eq (c+b-1) b
  rw [show c+b-1+1 = c+b by omega, Nat.add_sub_cancel] at h
  have hz := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at hz
  have hsign : (↑((b : ℤ).negOnePow) : ℤ) = (-1 : ℤ)^b :=
    Int.coe_negOnePow_natCast b
  rw [Ring.choose_neg, show (c : ℤ) + b - 1 = ((c+b-1 : ℕ) : ℤ) by omega,
    Ring.choose_natCast, Units.smul_def, smul_eq_mul, hsign]
  push_cast
  linear_combination ((-1 : ℤ)^b) * hz

theorem neg_choose_scaled (c b q : ℕ) (hc : 0 < c) (hq : 0 < q) :
    ((c + b : ℕ) : ℤ) * Ring.choose (-(c : ℤ)*(q : ℤ)) (b*q) =
      (-1 : ℤ)^(b*q) * (c : ℤ) * (((c + b)*q).choose (b*q) : ℤ) := by
  have h := neg_choose_proxy (c*q) (b*q) (Nat.mul_pos hc hq)
  rw [← Nat.add_mul] at h
  push_cast at h
  rw [← neg_mul] at h
  apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by positivity)
  push_cast
  linear_combination h

theorem neg_choose_scaled' (A : ℤ) (b q : ℕ) (hA : A < 0) (hq : 0 < q) :
    ((b : ℤ) - A) * Ring.choose (A * (q : ℤ)) (b*q) =
      (-1 : ℤ)^(b*q) * (-A) * ((((b : ℤ) - A).toNat*q).choose (b*q) : ℤ) := by
  let c := (-A).toNat
  have h : (c : ℤ) = -A := Int.toNat_of_nonneg (by omega)
  have hc : 0 < c := by omega
  rw [show (b : ℤ) - A = ((c+b : ℕ) : ℤ) by push_cast; omega,
    Int.toNat_natCast, show A = -(c : ℤ) by omega, neg_neg]
  exact neg_choose_scaled c b q hc hq

theorem neg_one_pow_mul_odd (b q : ℕ) (hq : Odd q) :
    (-1 : ℤ)^(b*q) = (-1 : ℤ)^b := by
  rw [mul_comm, pow_mul, hq.neg_one_pow]

/-- Transport an exact cross-multiplied natural proxy relation to signed upper indices. -/
theorem neg_choose_transport (A : ℤ) (b q n : ℕ)
    (hA : A < 0) (hq : 0 < q) (hn : 0 < n) (hqodd : Odd q) (hnodd : Odd n)
    (D P : ℤ)
    (h : (((((b : ℤ) - A).toNat * q).choose (b*q) : ℕ) : ℤ) * D =
         (((((b : ℤ) - A).toNat * n).choose (b*n) : ℕ) : ℤ) * P) :
    Ring.choose (A * (q : ℤ)) (b*q) * D = Ring.choose (A * (n : ℤ)) (b*n) * P := by
  have hq' := neg_choose_scaled' A b q hA hq
  have hn' := neg_choose_scaled' A b n hA hn
  rw [neg_one_pow_mul_odd b q hqodd] at hq'
  rw [neg_one_pow_mul_odd b n hnodd] at hn'
  apply mul_left_cancel₀ (show (b : ℤ) - A ≠ 0 by omega)
  simp only [← mul_assoc]
  rw [hq', hn']
  simpa only [mul_assoc] using congrArg (fun v : ℤ => (-1 : ℤ)^b * ((-A) * v)) h


end BalaDomain

/-! Exact factorial block identities for the A357508 supercongruence (private helper, claude-code). -/

namespace BalaGeneral

open Finset

def unitBlock (p q b : ℕ) : ℕ := ∏ i ∈ (Finset.Icc 1 q).filter (fun i => ¬ p ∣ i), (b * q + i)

lemma unitBlock_pos (p q b : ℕ) (_hp : 0 < p) : 0 < unitBlock p q b := by
  unfold unitBlock
  apply Finset.prod_pos
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi
  omega

/-- `(m + n)! = m! * ∏_{i=1}^n (m + i)`. -/
lemma factorial_add_eq (m n : ℕ) : (m + n).factorial = m.factorial * ∏ i ∈ Finset.Icc 1 n, (m + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, ← Nat.add_assoc,
      Nat.factorial_succ]
    ring

/-- Multiples of `p` in `[1, p*N]` contribute `p^N * ∏_{m=1}^N (aN + m)`. -/
lemma step (p N a : ℕ) (hp : 0 < p) :
    ∏ i ∈ Finset.Icc 1 (p * N), (a * (p * N) + i)
      = p ^ N * (∏ m ∈ Finset.Icc 1 N, (a * N + m)) * unitBlock p (p * N) a := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * N)) (fun i => p ∣ i)]
  unfold unitBlock
  congr 1
  have himg : (Finset.Icc 1 (p * N)).filter (fun i => p ∣ i) = (Finset.Icc 1 N).image (fun m => p * m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact Nat.le_of_mul_le_mul_left h2 hp
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by nlinarith, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p m⟩
  rw [himg, Finset.prod_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  have : ∀ m ∈ Finset.Icc 1 N, a * (p * N) + p * m = p * (a * N + m) := fun m _ => by ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel]

/-- `(k q)! = p^(k N) (k N)! ∏_{j<k} U_j` with `q = p N`. -/
lemma factorial_blocks (p N : ℕ) (hp : 0 < p) (k : ℕ) :
    (k * (p * N)).factorial
      = p ^ (k * N) * (k * N).factorial * ∏ j ∈ Finset.range k, unitBlock p (p * N) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * (p * N) = k * (p * N) + p * N by ring, factorial_add_eq, ih, step p N k hp,
      show (k + 1) * N = k * N + N by ring, factorial_add_eq, Finset.prod_range_succ, pow_add]
    ring

/-- Numerator and denominator unit products for the scaled binomial coefficient. -/
lemma binomial_blocks_general (p N A B : ℕ) (hp : 0 < p) (hBA : B ≤ A) :
    let q := p*N
    let P := fun k => ∏ j ∈ Finset.range k, unitBlock p q j
    (A*q).choose (B*q) * (P B * P (A-B)) = (A*N).choose (B*N) * P A := by
  dsimp only
  have hq := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right (p*N) hBA)
  have hN := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right N hBA)
  rw [← Nat.sub_mul] at hq hN
  have hex : p^(A*N) = p^(B*N)*p^((A-B)*N) := by
    rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le hBA]
  apply Nat.eq_of_mul_eq_mul_right
    (show 0 < p^(A*N) * (B*N).factorial * ((A-B)*N).factorial by positivity)
  calc
    _ = (A*(p*N)).choose (B*(p*N)) * (B*(p*N)).factorial * ((A-B)*(p*N)).factorial := by
      rw [factorial_blocks p N hp B, factorial_blocks p N hp (A-B), hex]
      ring
    _ = (A*(p*N)).factorial := hq
    _ = _ := by
      rw [factorial_blocks p N hp A, ← hN]
      ring

lemma unitBlock_zero_isUnit (p q M : ℕ) (hp : p.Prime) (hM : 0 < M) :
    IsUnit (unitBlock p q 0 : ZMod (p^M)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hM).mpr
  have hc : Nat.Coprime (unitBlock p q 0) p := by
    unfold unitBlock
    apply Nat.Coprime.prod_left
    intro i hi
    simpa using (hp.coprime_iff_not_dvd.mpr ((Finset.mem_filter.mp hi).2)).symm
  exact (hp.coprime_iff_not_dvd.mp hc.symm)

section GenericProducts
variable {R : Type*} [CommRing R]

def weight (b : ℕ) := b * (b+1) / 2

lemma two_weight (b : ℕ) : 2 * weight b = b*(b+1) := by
  unfold weight
  rw [Nat.mul_comm, Nat.div_mul_cancel]
  by_cases h : b%2=0
  · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _

def weightSum (k : ℕ) := ∑ j ∈ range k, weight j

lemma six_weightSum (k : ℕ) : 6*weightSum k + k = k^3 := by
  induction k with
  | zero => simp [weightSum]
  | succ k ih =>
    have h := two_weight k
    unfold weightSum at ih ⊢
    rw [Finset.sum_range_succ]
    nlinarith only [ih,h]

lemma weightSum_split (b d : ℕ) :
    2*weightSum (b+d) = 2*(weightSum b + weightSum d)+(b+d)*b*d := by
  have h1 := six_weightSum (b+d)
  have h2 := six_weightSum b
  have h3 := six_weightSum d
  nlinarith only [h1,h2,h3]

lemma prod_of_square_zero (U : ℕ → R) (u T : R) (hT : T*T = 0)
    (hU : ∀ j, U j = u*(1+(weight j : R)*T)) (k : ℕ) :
    (∏ j ∈ range k, U j) = u^k * (1+(weightSum k : R)*T) := by
  induction k with
  | zero => simp [weightSum]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, hU k]
    simp only [weightSum, Finset.sum_range_succ, Nat.cast_add, pow_succ]
    linear_combination u^(k+1)*((∑ j ∈ range k, weight j : ℕ) : R)*(weight k : R) * hT

lemma common_factor (T D : R) (h2 : (2 : R)*D = T) (a b : ℕ) (hba : b ≤ a) :
    ((weightSum a : R) - weightSum b - weightSum (a-b))*T =
      D*(a : R)*(b : R)*((a-b : ℕ) : R) := by
  have he := congrArg (fun k : ℕ => (k : R)) (weightSum_split b (a-b))
  push_cast at he
  rw [Nat.add_sub_of_le hba] at he
  have hs : (b : R) + ((a-b : ℕ) : R) = (a : R) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hba]
  rw [hs] at he
  rw [← h2]
  linear_combination D * he

lemma remove_products {u T D : R} (hu : IsUnit u) (hT : T*T=0) (h2 : (2 : R)*D=T)
    {a b : ℕ} (hba : b≤a) {X Y : R}
    (h : X * ((u^b*(1+(weightSum b : R)*T)) * (u^(a-b)*(1+(weightSum (a-b) : R)*T))) =
      Y * (u^a*(1+(weightSum a : R)*T))) :
    X = Y*(1+D*(a : R)*(b : R)*((a-b : ℕ) : R)) := by
  set wb : R := (weightSum b : R)
  set wd : R := (weightSum (a-b) : R)
  set wa : R := (weightSum a : R)
  have hb : X * (1+(wb+wd)*T) = Y*(1+wa*T) := by
    apply (hu.pow a).mul_left_cancel
    have hpow : u^b*u^(a-b) = u^a := by rw [← pow_add, Nat.add_sub_of_le hba]
    calc
      _ = X * ((u^b*(1+wb*T))*(u^(a-b)*(1+wd*T))) := by
        rw [← hpow]
        linear_combination - X*(u^b*u^(a-b))*wb*wd*hT
      _ = Y*(u^a*(1+wa*T)) := h
      _ = _ := by ring
  have hc : X = Y*(1+(wa-wb-wd)*T) := by
    calc
      X = (X * (1+(wb+wd)*T))*(1-(wb+wd)*T) := by
        linear_combination X*(wb+wd)^2*hT
      _ = Y*(1+(wa-wb-wd)*T) := by
        rw [hb]
        linear_combination -Y*wa*(wb+wd)*hT
  rw [hc, common_factor T D h2 a b hba]

end GenericProducts

def Bin (A B n : ℕ) : ℕ := Nat.choose (A*n) (B*n)


end BalaGeneral

namespace BalaGeneral

open Finset

def unitProd (p q k : ℕ) : ℕ :=
  ∏ j ∈ range k, unitBlock p q j

lemma scaled_of_nat (a b n : ℕ) :
    scaledChoose (a : ℤ) b n = (Bin a b n : ℤ) := by
  unfold scaledChoose Bin
  rw [← Nat.cast_mul, Ring.choose_natCast]

private theorem scaled_zero {A : ℤ} {b n : ℕ} (h0 : 0 ≤ A) (hA : A < (b : ℤ))
    (hn : 0 < n) : scaledChoose A b n = 0 := by
  let a := A.toNat
  have hac : (a : ℤ) = A := Int.toNat_of_nonneg h0
  have hab : a < b := by omega
  rw [← hac, scaled_of_nat, Bin, Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right hab hn),
    Nat.cast_zero]

/-- The same positive unit products control a signed upper index, before reduction. -/
private theorem signed_cross_data {A : ℤ} {b : ℕ} (h : A < 0 ∨ (b : ℤ) ≤ A) :
    ∃ a : ℕ, b ≤ a ∧ cubic (a : ℤ) b = cubic A b ∧
      ∀ (p N : ℕ), 0 < p → Odd p → 0 < N → Odd N →
        let q := p*N
        scaledChoose A b q * ((unitProd p q b : ℤ) * (unitProd p q (a-b) : ℤ)) =
          scaledChoose A b N * (unitProd p q a : ℤ) := by
  by_cases hA : A < 0
  · let a := ((b : ℤ)-A).toNat
    have hac : (a : ℤ) = (b : ℤ)-A := Int.toNat_of_nonneg (by omega)
    have hba : b ≤ a := by omega
    refine ⟨a,hba,?_,?_⟩
    · rw [hac]
      unfold cubic
      ring
    · intro p N hp hpodd hN hNodd
      dsimp only
      have hNat := binomial_blocks_general p N a b hp hba
      dsimp only at hNat
      have hInt := congrArg (fun i : ℕ => (i : ℤ)) hNat
      simp only [Nat.cast_mul] at hInt
      unfold scaledChoose
      apply BalaDomain.neg_choose_transport A b (p*N) N hA (Nat.mul_pos hp hN) hN
        (hpodd.mul hNodd) hNodd
      exact hInt
  · let a := A.toNat
    have hac : (a : ℤ) = A := Int.toNat_of_nonneg (by omega)
    have hba : b ≤ a := by omega
    refine ⟨a,hba,by rw [hac],?_⟩
    intro p N hp _ _ _
    dsimp only
    have hNat := binomial_blocks_general p N a b hp hba
    dsimp only at hNat
    have hInt := congrArg (fun i : ℕ => (i : ℤ)) hNat
    rw [← hac, scaled_of_nat, scaled_of_nat, Bin, Bin]
    simpa only [Nat.cast_mul, unitProd] using hInt

private theorem signed_cross_mod (p r M : ℕ) (hp : p.Prime) (h5 : 5≤p)
    {a b : ℕ} {A : ℤ}
    (hc : ∀ (p N : ℕ), 0 < p → Odd p → 0 < N → Odd N →
      let q := p*N
      scaledChoose A b q * ((unitProd p q b : ℤ) * (unitProd p q (a-b) : ℤ)) =
        scaledChoose A b N * (unitProd p q a : ℤ)) :
    let q := p^(r+1)
    let P := fun k => ∏ j ∈ Finset.range k, (unitBlock p q j : ZMod (p^M))
    (scaledChoose A b q : ZMod (p^M)) * (P b * P (a-b)) =
      (scaledChoose A b (p^r) : ZMod (p^M)) * P a := by
  have hpOdd := hp.eq_two_or_odd'.resolve_left (by omega)
  have h := hc p (p^r) hp.pos hpOdd (pow_pos hp.pos _) (hpOdd.pow : Odd (p^r))
  dsimp only at h ⊢
  rw [mul_comm p (p^r), ← pow_succ] at h
  have hR := congrArg (fun z : ℤ => (z : ZMod (p^M))) h
  simp only [Int.cast_mul, Int.cast_natCast] at hR
  simpa only [unitProd, Nat.cast_prod] using hR

theorem signed_low (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (low : ∀ r b : ℕ, 0<r →
      (unitBlock p (p^r) b : ZMod (p^3)) = (unitBlock p (p^r) 0 : ZMod (p^3)))
    (A : ℤ) (b r : ℕ) :
    (scaledChoose A b (p^r) : ZMod (p^3)) = ((Ring.choose A b : ℤ) : ZMod (p^3)) := by
  by_cases hA : A < 0 ∨ (b : ℤ) ≤ A
  · obtain ⟨a,hba,_,hc⟩ := signed_cross_data hA
    induction r with
    | zero => simp [scaledChoose]
    | succ r ih =>
      let u : ZMod (p^3) := unitBlock p (p^(r+1)) 0
      have hu : IsUnit u := unitBlock_zero_isUnit p (p^(r+1)) 3 hp (by decide)
      have he (k : ℕ) : (∏ j ∈ range k, (unitBlock p (p^(r+1)) j : ZMod (p^3))) = u^k := by
        simp_rw [low (r+1) _ (by omega)]
        simp [u]
      have H := signed_cross_mod p r 3 hp h5 hc
      dsimp only at H
      rw [he, he, he, ← pow_add, Nat.add_sub_of_le hba] at H
      exact ((hu.pow a).mul_right_cancel H).trans ih
  · have hb : Ring.choose A b = 0 := by
      simpa [scaledChoose] using (scaled_zero (A:=A) (b:=b) (n:=1) (by omega) (by omega) (by decide))
    rw [scaled_zero (by omega) (by omega) (pow_pos hp.pos _), hb]

theorem signed_high (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (r : ℕ) (hr : 2 ≤ r)
    {T : ZMod (p^(3*r+3))}
    (hT : T*T=0)
    (high : ∀ b : ℕ, (unitBlock p (p^r) b : ZMod (p^(3*r+3))) =
      (unitBlock p (p^r) 0 : ZMod (p^(3*r+3))) * (1+(weight b : ZMod (p^(3*r+3)))*T)) :
    let D := (2 : ZMod (p^(3*r+3)))⁻¹*T
    ∀ (A : ℤ) (b : ℕ),
      (scaledChoose A b (p^r) : ZMod (p^(3*r+3))) =
        (scaledChoose A b (p^(r-1)) : ZMod (p^(3*r+3))) *
          (1+D*(cubic A b : ZMod (p^(3*r+3)))) := by
  dsimp only
  intro A b
  by_cases hA : A < 0 ∨ (b : ℤ) ≤ A
  · obtain ⟨a,hba,hpoly,hc⟩ := signed_cross_data hA
    let R := ZMod (p^(3*r+3))
    have h2 : IsUnit (2 : R) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp (by omega)).mpr
        (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)
    have heD : (2 : R)*((2 : R)⁻¹*T)=T := by
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ h2, one_mul]
    have h := signed_cross_mod p (r-1) (3*r+3) hp h5 hc
    dsimp only at h
    rw [show r-1+1=r by omega] at h
    simp_rw [prod_of_square_zero _ _ _ hT high] at h
    have J := remove_products (unitBlock_zero_isUnit p (p^r) _ hp (by omega)) hT heD hba h
    have hpolyR : ((a : R)*(b : R)*((a-b : ℕ) : R)) = (cubic A b : R) := by
      have hNat : cubic (a : ℤ) b = ((a*b*(a-b) : ℕ) : ℤ) := by
        unfold cubic
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hba]
      rw [← hpoly, hNat, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul]
    rw [← hpolyR]
    simpa only [mul_assoc] using J
  · rw [scaled_zero (by omega) (by omega) (pow_pos hp.pos _),
      scaled_zero (by omega) (by omega) (pow_pos hp.pos _), Int.cast_zero, zero_mul]

end BalaGeneral

namespace BalaGeneral

/-- A uniform cubic correction for scaled generalized binomial coefficients. -/
theorem scaled_choose_expansion (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ZMod (p^(3*r+3)),
      (p : ZMod (p^(3*r+3)))^3 * C = 0 ∧
      ∀ (A : ℤ) (B : ℕ),
        (scaledChoose A B (p^r) : ZMod (p^(3*r+3))) =
          (scaledChoose A B (p^(r-1)) : ZMod (p^(3*r+3))) *
            (1 + C * (cubic A B : ZMod (p^(3*r+3)))) := by
  obtain ⟨T,hpT,hTT,hB⟩ := Bala.unitBlock_general hp hp5 r hr
  let R := ZMod (p^(3*r+3))
  refine ⟨(2 : R)⁻¹*T,?_,?_⟩
  · have h : (p : R)^3*T = 0 := by simpa only [Nat.cast_pow] using hpT
    linear_combination (2 : R)⁻¹ * h
  · exact signed_high p hp hp5 r hr hTT hB

/-- Bala's supercongruence, also including the trivial boundary k=0. -/
theorem bala_tower (m : ℤ) (k p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (r : ℕ) (hr : 2 ≤ r) :
    bala m k (p^r) ≡ bala m k (p^(r-1)) [ZMOD (p : ℤ)^(3*r+3)] := by
  obtain ⟨C,hC,hExp⟩ := scaled_choose_expansion p hp hp5 r hr
  apply bala_of_expansion C hC hExp
  intro A B
  have h := signed_low p hp hp5 (fun s b hs => Bala.block_low hp hp5 s b hs) A B (r-1)
  rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff]
  exact h

/-- The precise prime-power conjecture stated in OEIS A357508. -/
theorem bala_conjecture (m : ℤ) (k : ℕ) (_hk : 0 < k)
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (r : ℕ) (hr : 2 ≤ r) :
    bala m k (p^r) ≡ bala m k (p^(r-1)) [ZMOD (p : ℤ)^(3*r+3)] :=
  bala_tower m k p hp hp5 r hr

/-- The expression from the original registered A357508 specialization. -/
theorem special_a357508 (n : ℕ) :
    bala 2 1 n = ((4*n).choose (2*n) : ℤ) - 2*((4*n).choose n : ℤ) := by
  unfold bala
  rw [show (2 : ℤ)+2 = ((4 : ℕ) : ℤ) by decide, scaled_of_nat, scaled_of_nat]
  norm_num [Bin, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Ring.choose_natCast]

#print axioms scaled_choose_expansion
#print axioms bala_conjecture
#print axioms special_a357508

end BalaGeneral
