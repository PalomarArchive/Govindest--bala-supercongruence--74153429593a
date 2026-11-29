/-- Expanded October 2022 OEIS statement for comparison when appended to the proof file. -/
theorem audited_oeis_a357508_general (m : ℤ) (k : ℕ) (hk : 0 < k)
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (r : ℕ) (hr : 2 ≤ r) :
    let u : ℕ → ℤ := fun n =>
      Ring.choose ((m+2)*(n : ℤ)) ((k+1)*n) -
        Ring.choose m k * Ring.choose ((m+2)*(n : ℤ)) n
    u (p^r) ≡ u (p^(r-1)) [ZMOD (p : ℤ)^(3*r+3)] := by
  simpa only [BalaGeneral.bala, BalaGeneral.scaledChoose, one_mul]
    using BalaGeneral.bala_conjecture m k hk p hp hp5 r hr

#print axioms audited_oeis_a357508_general
