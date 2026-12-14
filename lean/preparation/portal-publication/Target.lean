import Mathlib

open scoped BigOperators

universe u v w x

/-- The fraction of ordered `k`-tuples of ideals with zero ideal product, for `2 ≤ k`. -/
noncomputable def ChakrabortyPatraConjecture411.idealZeroProductProbability (R : Type u) [CommRing R] (k : ℕ) : ℚ :=
  (Nat.card {I : Fin k → Ideal R // (∏ i, I i) = ⊥} : ℚ) /
    (Nat.card (Ideal R) : ℚ) ^ k

/-- The length of a nonzero finite chain ring, whose maximal ideal is unique and nilpotent. -/
noncomputable def ChakrabortyPatraConjecture411.loewyLength (A : Type u) [CommRing A] : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∃ M : Ideal A, M.IsMaximal ∧ M ^ n = ⊥}

/-- Chakraborty and Patra, arXiv:2608.14618v1, Conjecture 4.11. -/
def wishpool_target_prop : Prop :=
  ∀ (R : Type u) (S : Type v)
    [CommRing R] [Finite R] [IsPrincipalIdealRing R]
    [CommRing S] [Finite S] [IsPrincipalIdealRing S]
    (m l : ℕ) (A : Fin m → Type w) (B : Fin l → Type x)
    [∀ i, CommRing (A i)] [∀ j, CommRing (B j)]
    [∀ i, Finite (A i)] [∀ j, Finite (B j)]
    [∀ i, Nontrivial (A i)] [∀ j, Nontrivial (B j)],
    (∀ i (I J : Ideal (A i)), I ≤ J ∨ J ≤ I) →
    (∀ j (I J : Ideal (B j)), I ≤ J ∨ J ≤ I) →
    (R ≃+* ((i : Fin m) → A i)) →
    (S ≃+* ((j : Fin l) → B j)) →
    (∀ k : ℕ, 2 ≤ k → ChakrabortyPatraConjecture411.idealZeroProductProbability R k = ChakrabortyPatraConjecture411.idealZeroProductProbability S k) →
    m = l ∧ ∃ e : Fin m ≃ Fin l, ∀ i, ChakrabortyPatraConjecture411.loewyLength (A i) = ChakrabortyPatraConjecture411.loewyLength (B (e i))
