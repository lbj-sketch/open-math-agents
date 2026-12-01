import OMAReductions.R_oeis_a000009_R8_H2_R1_H2_R1
import Mathlib

/-! A mod-four formula for strict partitions at generalized pentagonal indices. -/

namespace StrictPartitions

open scoped Classical in
noncomputable def squareSeries : PowerSeries (ZMod 4) :=
  PowerSeries.mk (fun n => if 0 < n ∧ IsSquare n then 1 else 0)

end StrictPartitions

namespace StrictPartitions

private theorem all_factors_odd (s : Finset ℕ) (f : ℕ → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, Nat.odd_mul, ih]

/-- A positive integer has odd divisor count exactly when each prime
exponent in its factorization is even. -/
theorem divisor_parity (n : ℕ) (hn : 0 < n) :
    Odd n.divisors.card ↔ IsSquare n := by
  rw [Nat.card_divisors hn.ne', all_factors_odd]
  constructor
  · intro h
    rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    apply Finset.isSquare_prod
    intro p hp
    have he : Even (n.factorization p) := by
      have h' := Nat.odd_iff.mp (h p hp)
      rw [Nat.even_iff]
      omega
    obtain ⟨j,hj⟩ := he
    exact ⟨p ^ j, by rw [hj, pow_add]⟩
  · rintro ⟨a, rfl⟩ p _
    have ha : a ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.factorization_mul ha ha, Finsupp.add_apply]
    exact ⟨a.factorization p, by omega⟩

open scoped Classical in
theorem twice_divisor_card (n : ℕ) (hn : 0 < n) :
    (2 : ZMod 4) * n.divisors.card = if IsSquare n then 2 else 0 := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  by_cases hs : IsSquare n
  · rw [if_pos hs]
    obtain ⟨t, ht⟩ := (divisor_parity n hn).mpr hs
    rw [ht]
    push_cast
    linear_combination (t : ZMod 4) * h4
  · rw [if_neg hs]
    have hnot : ¬ Odd n.divisors.card := fun h => hs ((divisor_parity n hn).mp h)
    have even : Even n.divisors.card := by
      rw [Nat.even_iff]
      rw [Nat.odd_iff] at hnot
      omega
    obtain ⟨t,ht⟩ := even
    rw [ht]
    push_cast
    linear_combination (t : ZMod 4) * h4

/-- Modulo four, twice the divisor series records the positive squares. -/
theorem two_divisor_series :
    2 * PowerSeries.mk (fun k : ℕ => (k.divisors.card : ZMod 4)) =
    2 * StrictPartitions.squareSeries := by
  ext n
  simp only [two_mul, map_add, PowerSeries.coeff_mk, squareSeries]
  classical
  rcases n with _ | n
  · simp
  · by_cases hs : IsSquare (n + 1) <;>
      simpa [two_mul, Nat.succ_pos, hs, one_add_one_eq_two] using
        twice_divisor_card (n + 1) (by omega)

end StrictPartitions

namespace StrictPartitions

open PowerSeries Filter
open scoped PowerSeries.WithPiTopology Topology

private abbrev R := ZMod 4
private abbrev PS := PowerSeries R

private noncomputable def lambert (m : ℕ) : PS :=
  PowerSeries.mk fun n => if 0 < n ∧ m ∣ n then 1 else 0

private theorem lambert_shift (m : ℕ) (hm : 0 < m) :
    lambert m - lambert m * X ^ m = X ^ m := by
  ext n
  simp only [map_sub, coeff_mul_X_pow', coeff_X_pow, lambert, coeff_mk]
  rcases lt_trichotomy n m with hn | rfl | hn
  · have h : ¬ (0 < n ∧ m ∣ n) := fun h => (Nat.le_of_dvd h.1 h.2).not_gt hn
    simp [h, hn.not_ge, hn.ne]
  · simp [hm]
  · have hpos : 0 < n - m := by omega
    have hd : m ∣ n - m ↔ m ∣ n := Nat.dvd_sub_iff_left hn.le (dvd_refl m)
    simp [hn.le, hpos, hm.trans hn, hd, hn.ne']

private theorem one_factor (m : ℕ) (hm : 0 < m) :
    (1 - X ^ m : PS) * (1 + 2 * lambert m) = 1 + X ^ m := by
  linear_combination 2 * lambert_shift m hm

private theorem nilpotent_two : (2 : PS) * 2 = 0 := by
  have h : (2 : R) * 2 = 0 := by decide
  have hC : PowerSeries.C (2 : R) = (2 : PS) := map_ofNat _ _
  simpa only [map_mul, map_zero, hC] using congrArg (PowerSeries.C (R := R)) h

private theorem product_expansion (s : Finset ℕ) :
    (∏ i ∈ s, (1 + X ^ (i + 1) : PS)) =
      (∏ i ∈ s, (1 - X ^ (i + 1) : PS)) * (1 + 2 * ∑ i ∈ s, lambert (i+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, ih,
      ← one_factor (i+1) (by omega)]
    linear_combination (1 - (X : PS) ^ (i+1)) *
      (∏ j ∈ s, (1 - (X : PS) ^ (j+1))) * lambert (i+1) *
      (∑ j ∈ s, lambert (j+1)) * nilpotent_two

private noncomputable def divisorSeries : PS :=
  PowerSeries.mk fun n => (n.divisors.card : R)

private theorem hasSum_lambert :
    HasSum (fun i : ℕ => lambert (i + 1)) divisorSeries := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  let f : ℕ → R := fun m => if 0 < n ∧ m ∣ n then 1 else 0
  have hf : HasSum f (∑ m ∈ n.divisors, f m) := by
    apply hasSum_sum_of_ne_finset_zero
    intro m hm
    simp only [Nat.mem_divisors] at hm
    simp [f, show ¬ (0 < n ∧ m ∣ n) from fun h => hm ⟨h.2, h.1.ne'⟩]
  have he : (∑ m ∈ n.divisors, f m) = (n.divisors.card : R) := by
    calc
      _ = ∑ m ∈ n.divisors, (1 : R) := by
        apply Finset.sum_congr rfl
        intro m hm
        obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hm
        simp [f, Nat.pos_of_ne_zero hn, hd]
      _ = _ := by simp
  rw [he] at hf
  simp only [lambert, divisorSeries, coeff_mk]
  change HasSum (fun i => f (i+1)) (n.divisors.card : R)
  have hz : f 0 = 0 := by simp [f]; omega
  exact (hasSum_nat_add_iff 1).2 (by simpa [hz] using hf)

private theorem strict_product :
    HasProd (fun i : ℕ => (1 + X ^ (i + 1) : PS))
      (PowerSeries.mk fun n => (OMA.S_oeis_a000009.strictPartitionCount n : R)) := by
  simpa [Finset.sum_range_succ, Nat.Partition.countRestricted_two,
    OMA.S_oeis_a000009.strictPartitionCount] using
    (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted R (m := 2) (by decide))

/-- The strict-partition generating function equals Euler's signed pentagonal series
times one plus twice the divisor-count series over `ZMod 4`. -/
theorem strictPartitionCount_mod_four_divisors (n : ℕ) :
    (OMA.S_oeis_a000009.strictPartitionCount n : ZMod 4) =
      coeff n (pentagonalSeries (ZMod 4) *
        (1 + 2 * PowerSeries.mk (fun k : ℕ => (k.divisors.card : ZMod 4)))) := by
  have he := WithPiTopology.hasProd_one_sub_X_pow R
  have ht := Filter.Tendsto.mul he (tendsto_const_nhds (x := (1 : PS)) |>.add
    (tendsto_const_nhds (x := (2 : PS)) |>.mul hasSum_lambert))
  have ht' : HasProd (fun i : ℕ => (1 + X ^ (i+1) : PS))
      (pentagonalSeries R * (1 + 2 * divisorSeries)) := by
    apply Filter.Tendsto.congr' _ ht
    exact Filter.Eventually.of_forall fun s => (product_expansion s).symm
  simpa only [coeff_mk, divisorSeries] using congrArg (coeff n) (strict_product.unique ht')

/-- The divisor correction modulo four is supported exactly on the positive squares. -/
theorem strictPartitionCount_mod_four_series (n : ℕ) :
    (OMA.S_oeis_a000009.strictPartitionCount n : ZMod 4) =
      coeff n (pentagonalSeries (ZMod 4) * (1 + 2 * squareSeries)) := by
  rw [strictPartitionCount_mod_four_divisors, two_divisor_series]

end StrictPartitions

namespace StrictPartitions

open Finset PowerSeries
open scoped Classical

theorem signed_pent_coeff (m : ℕ) :
    2 * (pentagonalSeries (ZMod 4)).coeff m =
      if m ∈ Set.range pentagonal then 2 else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd j with hj | hj
    · rw [Int.negOnePow_even _ hj]
      norm_num
    · rw [Int.negOnePow_odd _ hj]
      decide
  · simp [coeff_pentagonalSeries_eq_zero _ h]

theorem count_square_indices (n : ℕ) :
    ((Icc 1 n.sqrt).filter
      (fun s => ∃ j : ℤ, n = pentagonal j + s^2)).card =
    ((range (n+1)).filter
      (fun i => 0 < i ∧ IsSquare i ∧ n-i ∈ Set.range pentagonal)).card := by
  apply card_bij (fun s _ => s^2)
  · intro s hs
    obtain ⟨hs, j, hj⟩ := mem_filter.mp hs
    obtain ⟨hs, _⟩ := mem_Icc.mp hs
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), by positivity, ⟨s, by ring⟩, j, ?_⟩
    omega
  · intro x _ y _ heq
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp heq
  · intro i hi
    obtain ⟨hir, hi, ⟨s, rfl⟩, j, hj⟩ := mem_filter.mp hi
    have hsn := mem_range.mp hir
    have hsq : s*s ≤ n := by omega
    refine ⟨s, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.le_sqrt.mpr hsq⟩, j, ?_⟩, by ring⟩
    · by_contra! h
      have : s = 0 := by omega
      simp [this] at hi
    · simpa only [pow_two] using (show n = pentagonal j + s*s by omega)

theorem square_series_coeff (k : ℤ) :
    (pentagonalSeries (ZMod 4) * (1 + 2 * squareSeries)).coeff (pentagonal k) =
      (k.negOnePow : ZMod 4) + 2 *
        (((Icc 1 (pentagonal k).sqrt).filter
          (fun s => ∃ j : ℤ, pentagonal k = pentagonal j + s ^ 2)).card : ZMod 4) := by
  let E := pentagonalSeries (ZMod 4)
  let n := pentagonal k
  change (E*(1+2*squareSeries)).coeff n = _
  rw [show E*(1+2*squareSeries) = E+(squareSeries*E+squareSeries*E) by ring]
  rw [map_add, map_add, ← two_mul]
  change E.coeff (pentagonal k) + _ = _
  rw [show E.coeff (pentagonal k) = (k.negOnePow : ZMod 4) by simp [E]]
  congr 1
  rw [count_square_indices, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  change (∑ i ∈ range (n+1), (2:ZMod 4) * (squareSeries.coeff i * E.coeff (n-i))) = _
  rw [← sum_boole]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : 0 < i ∧ IsSquare i
  · simp [squareSeries, hs, E, n, signed_pent_coeff]
  · simp [squareSeries, hs]
    exact fun hi hi' => (hs ⟨hi, hi'⟩).elim

end StrictPartitions

namespace StrictPartitions

/-- In the four inert classes modulo 24, the character of -24 equals -1.
The reciprocity period for -6 is 24, and the extra factor 4 is a square. -/
theorem inert_character {p : ℕ} (hp : p.Prime)
    (hr : p % 24 ∈ ([13, 17, 19, 23] : List ℕ)) :
    jacobiSym (-24) p = -1 := by
  have ho : Odd p := hp.odd_of_ne_two (by
    rintro rfl
    norm_num at hr)
  have hperiod : jacobiSym (-6) p = jacobiSym (-6) (p % 24) :=
    jacobiSym.mod_right (-6) ho
  rw [show (-24 : ℤ) = (-6) * 4 by decide, jacobiSym.mul_left,
    jacobiSym.at_four ho, mul_one, hperiod]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h <;> rw [h] <;> norm_num

/-- Vanishing of the norm form modulo an inert prime forces both coordinates
to vanish modulo the same prime. -/
theorem inert_dvd_coordinates {p : ℕ} (hp : p.Prime)
    (hr : p % 24 ∈ ([13, 17, 19, 23] : List ℕ)) (x y : ℤ)
    (hd : (p : ℤ) ∣ x ^ 2 + 24 * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply jacobiSym.prime_dvd_of_eq_neg_one (inert_character hp hr)
  simpa only [neg_mul, sub_neg_eq_add] using hd

end StrictPartitions

namespace StrictPartitions

noncomputable def squareWitnesses (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n.sqrt).filter (fun s => ∃ j : ℤ, n = pentagonal j + s^2)

theorem mem_squareWitnesses {n s : ℕ} :
    s ∈ squareWitnesses n ↔ 0 < s ∧ ∃ j : ℤ, n = pentagonal j + s^2 := by
  classical
  rw [squareWitnesses, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hs, _⟩, hj⟩
    exact ⟨hs, hj⟩
  · rintro ⟨hs, j, hj⟩
    exact ⟨⟨hs, Nat.le_sqrt'.2 (by omega)⟩, j, hj⟩

private theorem disc (k : ℤ) :
    24 * (pentagonal k : ℤ) + 1 = (6*k-1)^2 := by
  linear_combination 12 * two_mul_natCast_pentagonal k

theorem squareRepresentation_iff (k j : ℤ) (s : ℕ) :
    pentagonal k = pentagonal j + s^2 ↔
      (6*k-1)^2 = (6*j-1)^2 + 24*(s:ℤ)^2 := by
  rw [← disc, ← disc]
  constructor
  · intro h
    have e : (pentagonal k : ℤ) = (pentagonal j : ℤ) + (s:ℤ)^2 := by exact_mod_cast h
    linarith
  · intro h
    have e : (pentagonal k : ℤ) = (pentagonal j : ℤ) + (s:ℤ)^2 := by linarith
    exact_mod_cast e

private theorem scaled_coord (h k : ℤ) :
    6*((6*h+1)*k-h)-1 = (6*h+1)*(6*k-1) := by ring

private theorem scale_repr_iff (h k i : ℤ) (p s : ℕ)
    (hp : (6*h+1).natAbs = p) :
    pentagonal ((6*h+1)*k-h) = pentagonal ((6*h+1)*i-h) + (p*s)^2 ↔
    pentagonal k = pentagonal i + s^2 := by
  have ht : 6*h+1 ≠ 0 := by omega
  have hs : (p:ℤ)^2 = (6*h+1)^2 := by
    rw [← hp, Int.natCast_natAbs, sq_abs]
  rw [squareRepresentation_iff, squareRepresentation_iff, scaled_coord, scaled_coord]
  push_cast
  simp only [mul_pow, hs]
  constructor
  · intro e
    apply mul_left_cancel₀ (pow_ne_zero 2 ht) (a := (6*h+1)^2)
    linear_combination e
  · intro e
    linear_combination (6*h+1)^2 * e

/-- Positive square coordinates are carried bijectively through an inert scaling. -/
theorem squareWitnesses_card_scale_of_dvd (h k : ℤ) (p : ℕ)
    (hp : (6*h+1).natAbs = p) (hpos : 0 < p)
    (hinert : ∀ x y : ℤ, (p:ℤ) ∣ x^2 + 24*y^2 →
      (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y) :
    (squareWitnesses (pentagonal ((6*h+1)*k-h))).card =
      (squareWitnesses (pentagonal k)).card := by
  classical
  symm
  apply Finset.card_bij (fun s _ => p*s)
  · intro s hs
    obtain ⟨hs, j, hj⟩ := mem_squareWitnesses.mp hs
    exact mem_squareWitnesses.mpr ⟨Nat.mul_pos hpos hs, (6*h+1)*j-h,
      (scale_repr_iff h k j p s hp).mpr hj⟩
  · intro s _ z _ eq
    exact Nat.eq_of_mul_eq_mul_left hpos eq
  · intro b hb
    obtain ⟨hb, j, hj⟩ := mem_squareWitnesses.mp hb
    have e := (squareRepresentation_iff _ _ _).mp hj
    rw [scaled_coord] at e
    have hd : (p:ℤ) ∣ (6*j-1)^2 + 24*(b:ℤ)^2 := by
      rw [← e, ← hp, Int.natAbs_dvd]
      exact ⟨(6*h+1)*(6*k-1)^2, by ring⟩
    obtain ⟨hx, hy⟩ := hinert _ _ hd
    rw [← hp, Int.natAbs_dvd] at hx
    obtain ⟨z, hz⟩ := hx
    obtain ⟨s, hs⟩ := Int.natCast_dvd_natCast.mp hy
    have hi : (6*h+1)*(j-h*z)-h = j := by linear_combination h*hz
    have hspos : 0 < s := by
      by_contra!
      have : s = 0 := by omega
      simp [this] at hs
      omega
    refine ⟨s, mem_squareWitnesses.mpr ⟨hspos, j-h*z, ?_⟩, hs.symm⟩
    apply (scale_repr_iff h k (j-h*z) p s hp).mp
    rwa [hi, ← hs]

theorem squareWitnesses_card_scale (h k : ℤ) (p : ℕ)
    (habs : (6*h+1).natAbs = p) (hprime : p.Prime)
    (hr : p % 24 ∈ ([13, 17, 19, 23] : List ℕ)) :
    (squareWitnesses (pentagonal ((6*h+1)*k-h))).card =
      (squareWitnesses (pentagonal k)).card :=
  squareWitnesses_card_scale_of_dvd h k p habs hprime.pos
    (inert_dvd_coordinates hprime hr)


end StrictPartitions

namespace StrictPartitions

open OMA.S_oeis_a000009
open scoped Classical

/-- The modulo-four formula after an inert prime-square scaling, including the
identity case. Its type is the expanded official step R8.H2.R1.H2.R1.H2. -/
theorem inert_pentagonal_mod_four : ∀ h k : ℤ, (h = 0 ∨ (6*h+1).natAbs.Prime ∧
    (6*h+1).natAbs % 24 ∈ ([13,17,19,23] : List ℕ)) →
    (strictPartitionCount (pentagonal ((6*h+1)*k-h)) : ZMod 4) =
      ((h+k).negOnePow : ZMod 4) + 2 * (((Finset.Icc 1 (pentagonal k).sqrt).filter
        (fun s => ∃ j : ℤ, pentagonal k = pentagonal j + s^2)).card : ZMod 4) := by
  intro h k hcase
  rw [strictPartitionCount_mod_four_series, square_series_coeff]
  have hsign : ((6*h+1)*k-h).negOnePow = (h+k).negOnePow := by
    apply (Int.negOnePow_eq_iff _ _).mpr
    exact ⟨3*h*k-h, by ring⟩
  rw [hsign]
  change _ + 2 * ((squareWitnesses (pentagonal ((6*h+1)*k-h))).card : ZMod 4) =
    _ + 2 * ((squareWitnesses (pentagonal k)).card : ZMod 4)
  rcases hcase with rfl | ⟨hp, hr⟩
  · simp
  · rw [squareWitnesses_card_scale h k _ rfl hp hr]


end StrictPartitions

theorem OMA.solution : OMA.R_oeis_a000009_R8_H2_R1_H2_R1.H2 := StrictPartitions.inert_pentagonal_mod_four
