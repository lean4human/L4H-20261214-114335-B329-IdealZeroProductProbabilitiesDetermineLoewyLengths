import Target

open Set

private theorem local_of_chain (A : Type*) [CommRing A] [Nontrivial A]
    (hchain : ∀ I J : Ideal A, I ≤ J ∨ J ≤ I) : IsLocalRing A := by
  obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
  refine IsLocalRing.of_unique_max_ideal ⟨M,hM,fun J hJ => ?_⟩
  rcases hchain J M with h | h
  · exact hJ.eq_of_le hM.ne_top h
  · exact (hM.eq_of_le hJ.ne_top h).symm

private theorem loewy_spec (A : Type*) [CommRing A] [Finite A] [IsLocalRing A] :
    let e := ChakrabortyPatraConjecture411.loewyLength A
    let M := IsLocalRing.maximalIdeal A
    0 < e ∧ ∀ n : ℕ, M ^ n = ⊥ ↔ e ≤ n := by
  let M := IsLocalRing.maximalIdeal A
  let e := ChakrabortyPatraConjecture411.loewyLength A
  let : IsArtinianRing A := isArtinian_of_finite
  obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance
  have hn' : M ^ n = ⊥ := hn
  have hn0 : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    subst n
    simp at hn'
  let P : Set ℕ := {n | 0 < n ∧ ∃ J : Ideal A, J.IsMaximal ∧ J ^ n = ⊥}
  have hs : P.Nonempty := ⟨n,hn0,M,IsLocalRing.maximalIdeal.isMaximal A,hn'⟩
  have he : e ∈ P := Nat.sInf_mem hs
  obtain ⟨he0,J,hJ,heM⟩ := he
  rw [IsLocalRing.eq_maximalIdeal hJ] at heM
  change 0 < e ∧ ∀ n, M ^ n = ⊥ ↔ e ≤ n
  refine ⟨he0,fun n => ⟨?_,?_⟩⟩
  · intro hn
    have hn0 : 0 < n := by
      by_contra! h
      have hz : n = 0 := by omega
      subst n
      simp at hn
    exact Nat.sInf_le (show n ∈ P from ⟨hn0,M,IsLocalRing.maximalIdeal.isMaximal A,hn⟩)
  · intro hen
    have h := Ideal.pow_le_pow_right (I := M) hen
    rw [heM] at h
    exact le_bot_iff.mp h

private theorem pow_stable_after {A : Type*} [CommRing A] (M : Ideal A) (n : ℕ)
    (h : M ^ (n+1) = M ^ n) (t : ℕ) : M ^ (n+t) = M ^ n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, h]

private theorem succ_pow_separates {A : Type*} [CommRing A] [Finite A]
    [IsLocalRing A] {n : ℕ} (hn : n < ChakrabortyPatraConjecture411.loewyLength A) :
    (IsLocalRing.maximalIdeal A)^(n+1) < (IsLocalRing.maximalIdeal A)^n := by
  let M := IsLocalRing.maximalIdeal A
  let e := ChakrabortyPatraConjecture411.loewyLength A
  have hM := (loewy_spec A).2
  change M^(n+1) < M^n
  apply lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ _))
  intro h
  have he := pow_stable_after M n h (e-n)
  rw [Nat.add_sub_of_le hn.le, (hM e).mpr le_rfl] at he
  exact (not_le_of_gt hn) ((hM n).mp he.symm)

private theorem all_ideals_are_powers {A : Type*} [CommRing A] [Finite A]
    [IsLocalRing A] [IsPrincipalIdealRing A] (I : Ideal A) :
    ∃ n : Fin (ChakrabortyPatraConjecture411.loewyLength A+1),
      (IsLocalRing.maximalIdeal A)^n.val = I := by
  classical
  let M := IsLocalRing.maximalIdeal A
  let e := ChakrabortyPatraConjecture411.loewyLength A
  have hMe : M^e = ⊥ := (loewy_spec A).2 e |>.mpr le_rfl
  let s := Finset.filter (fun n : ℕ => I ≤ M^n) (Finset.range (e+1))
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  let n := s.max' hs
  have hn := Finset.mem_filter.mp (Finset.max'_mem s hs)
  have hne : n < e+1 := Finset.mem_range.mp hn.1
  have hI : I ≤ M^n := hn.2
  refine ⟨⟨n,hne⟩,le_antisymm ?_ hI⟩
  by_cases hh : n = e
  · change M^n ≤ I
    rw [hh,hMe]
    exact bot_le
  have hnl : n < e := by omega
  have hnext : ¬ I ≤ M^(n+1) := by
    intro hx
    have h := Finset.le_max' s (n+1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hx⟩)
    exact (Nat.not_succ_le_self n) h
  change ¬ ∀ x, x ∈ I → x ∈ M^(n+1) at hnext
  push Not at hnext
  obtain ⟨x,hx,hx'⟩ := hnext
  let π := Submodule.IsPrincipal.generator M
  have hπ : Ideal.span ({π} : Set A) = M := Ideal.span_singleton_generator M
  have hp (j : ℕ) : Ideal.span ({π^j} : Set A) = M^j := by
    rw [← Ideal.span_singleton_pow, hπ]
  have hxmem := hI hx
  rw [← hp n] at hxmem
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hxmem
  have hua : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp (fun ham => hx' (by
    rw [← hp (n+1), Ideal.mem_span_singleton']
    change a ∈ M at ham
    rw [← hπ, Ideal.mem_span_singleton'] at ham
    obtain ⟨b,rfl⟩ := ham
    exact ⟨b, by rw [pow_succ, ← ha]; ring⟩))
  obtain ⟨u,rfl⟩ := hua
  rw [← hp n, Ideal.span_le, Set.singleton_subset_iff]
  change π^n ∈ I
  simpa only [← ha, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    using I.mul_mem_left (↑u⁻¹) hx

private noncomputable def power_equiv (A : Type*) [CommRing A] [Finite A]
    [IsLocalRing A] [IsPrincipalIdealRing A] :
    Fin (ChakrabortyPatraConjecture411.loewyLength A+1) ≃ Ideal A := by
  let M := IsLocalRing.maximalIdeal A
  let e := ChakrabortyPatraConjecture411.loewyLength A
  have strict {i j : Fin (e+1)} (h : i < j) : M^j.val < M^i.val := by
    have hi : i.val < e := by have := j.isLt; change i.val < j.val at h; omega
    exact (Ideal.pow_le_pow_right (show i.val+1 ≤ j.val from h)).trans_lt
      (succ_pow_separates (A := A) hi)
  exact Equiv.ofBijective (fun n : Fin (e+1) => M ^ n.val)
    ⟨fun i j h => by
      rcases lt_trichotomy i j with hi | he | hj
      · exact ((ne_of_lt (strict hi)) h.symm).elim
      · exact he
      · exact ((ne_of_lt (strict hj)) h).elim,
      all_ideals_are_powers⟩

private def NonzeroExponents (e k : ℕ) :=
  {a : Fin k → Fin (e+1) // (∑ i, (a i).val) < e}

private noncomputable def exponent_multiset {e k : ℕ} (he : 0 < e) :
    NonzeroExponents e k ≃ Sym (Option (Fin k)) (e-1) := by
  classical
  let asMultiset (a : Fin k → Fin (e+1)) :=
    Finset.univ.val.bind (fun i => Multiset.replicate (a i).val (some i))
  have hcard (a : Fin k → Fin (e+1)) :
      (asMultiset a).card = ∑ i, (a i).val := by
    simp [asMultiset, Multiset.card_bind, Finset.sum]
  have hnone (a : Fin k → Fin (e+1)) : (asMultiset a).count none = 0 := by
    simp [asMultiset, Multiset.count_bind, Multiset.count_replicate]
  have hsome (a : Fin k → Fin (e+1)) (i : Fin k) :
      (asMultiset a).count (some i) = (a i).val := by
    dsimp only [asMultiset]
    rw [Multiset.count_bind]
    change (∑ j, (Multiset.replicate (a j).val (some j)).count (some i)) = _
    simp [Multiset.count_replicate]
  let padding (a : Fin k → Fin (e+1)) := e-1-(asMultiset a).card
  let word (s : Sym (Option (Fin k)) (e-1)) (i : Fin k) : Fin (e+1) :=
    ⟨s.1.count (some i),
      lt_of_le_of_lt (Multiset.count_le_card _ _) (by
        change s.1.card < e+1
        rw [s.property]
        omega)⟩
  have hsums (s : Sym (Option (Fin k)) (e-1)) :
      s.1.count none + (∑ i, (word s i).val) = e-1 := by
    have hh := Multiset.sum_count_eq_card (s := Finset.univ) (m := s.1)
      (fun a _ => Finset.mem_univ a)
    rw [Fintype.sum_option] at hh
    exact hh.trans s.property
  refine {
    toFun := fun a => ⟨asMultiset a.val + Multiset.replicate (padding a.val) none, by
      rw [Multiset.card_add, Multiset.card_replicate]
      dsimp [padding]
      have hh := a.property
      rw [← hcard] at hh
      omega⟩
    invFun := fun s => ⟨word s, by have := hsums s; omega⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro a
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (asMultiset a.val + Multiset.replicate (padding a.val) none).count (some i) = _
    simp [Multiset.count_replicate,hsome]
  · intro s
    apply Sym.coe_injective
    apply Multiset.ext.mpr
    intro i
    change (asMultiset (word s) + Multiset.replicate (padding (word s)) none).count i = _
    cases i with
    | none =>
      rw [Multiset.count_add, hnone, zero_add, Multiset.count_replicate_self]
      change e-1-(asMultiset (word s)).card = s.val.count none
      rw [hcard]
      have hh := hsums s
      omega
    | some i =>
      simp [Multiset.count_replicate, hsome, word]

private theorem exponent_count {e k : ℕ} (he : 0 < e) :
    Nat.card (NonzeroExponents e k) = (k+(e-1)).choose (e-1) := by
  rw [Nat.card_congr (exponent_multiset he), Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]
  rw [Fintype.card_option, Fintype.card_fin]
  congr 1
  omega

private noncomputable def q (e k : ℕ) : ℚ :=
  ((k+(e-1)).choose (e-1) : ℚ) / ((e : ℚ)+1)^k

private theorem nonzero_probability {A : Type*} [CommRing A] [Finite A] [IsLocalRing A]
    [IsPrincipalIdealRing A] (k : ℕ) :
    1 - ChakrabortyPatraConjecture411.idealZeroProductProbability A k =
      q (ChakrabortyPatraConjecture411.loewyLength A) k := by
  classical
  let e := ChakrabortyPatraConjecture411.loewyLength A
  let M := IsLocalRing.maximalIdeal A
  have he : 0 < e := (loewy_spec A).1
  let E : (Fin k → Fin (e+1)) ≃ (Fin k → Ideal A) :=
    Equiv.piCongrRight (fun _ => power_equiv A)
  have hE (a : Fin k → Fin (e+1)) :
      (∏ i, E a i) = ⊥ ↔ e ≤ ∑ i, (a i).val := by
    change (∏ i, M ^ (a i).val) = ⊥ ↔ _
    rw [Finset.prod_pow_eq_pow_sum]
    exact (loewy_spec A).2 _
  have EE : NonzeroExponents e k ≃ {a : Fin k → Ideal A // (∏ i, a i) ≠ ⊥} :=
    E.subtypeEquiv fun a => by
      change (∑ i, (a i).val) < e ↔ ¬ ((∏ i, E a i) = ⊥)
      rw [hE, not_le]
  have hc₁ := Nat.card_congr EE
  have hc₂ := Nat.card_congr (power_equiv A)
  rw [Nat.card_fin] at hc₂
  have hc := Nat.card_congr (Equiv.sumCompl (fun a : Fin k → Ideal A => (∏ i, a i) = ⊥))
  rw [Nat.card_sum, Nat.card_fun, Nat.card_fin, ← hc₂, ← hc₁, exponent_count he] at hc
  unfold ChakrabortyPatraConjecture411.idealZeroProductProbability q
  rw [← hc₂, Nat.cast_add, Nat.cast_one]
  have hden : ((e : ℚ) + 1)^k ≠ 0 := by positivity
  have hca : (Nat.card {a : Fin k → Ideal A // (∏ i, a i) = ⊥} : ℚ) +
      ((k+(e-1)).choose (e-1) : ℚ) = ((e : ℚ)+1)^k := by exact_mod_cast hc
  apply (eq_div_iff hden).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hden]
  linarith

private theorem product_probability {R : Type*} [CommRing R] [Finite R] {m : ℕ}
    (A : Fin m → Type*) [∀ j, CommRing (A j)] [∀ j, Finite (A j)]
    (e : R ≃+* ((j : Fin m) → A j)) (k : ℕ) :
    ChakrabortyPatraConjecture411.idealZeroProductProbability R k =
      ∏ j, ChakrabortyPatraConjecture411.idealZeroProductProbability (A j) k := by
  classical
  let F : Ideal R ≃ ∀ j, Ideal (A j) :=
    e.symm.idealComapOrderIso.toEquiv.trans Ideal.piOrderIso.toEquiv
  have hmap (I : Ideal R) (j : Fin m) :
      F I j = Ideal.map ((Pi.evalRingHom A j).comp e.toRingHom) I := by
    change (I.comap e.symm.toRingHom).map (Pi.evalRingHom A j) = _
    rw [← Ideal.map_map]
    congr 1
    symm
    apply le_antisymm
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy
      simpa using hx
    · intro y hy
      exact (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mpr
        ⟨e.symm y,hy,e.apply_symm_apply y⟩
  let G : (Fin k → Ideal R) ≃ ((j : Fin m) → Fin k → Ideal (A j)) :=
    (Equiv.piCongrRight (fun _ : Fin k => F)).trans (Equiv.piComm (fun _ j => Ideal (A j)))
  have hzero (I : Fin k → Ideal R) : (∏ i, I i) = ⊥ ↔ ∀ j, (∏ i, G I j i) = ⊥ := by
    have hprod (j : Fin m) : F (∏ i, I i) j = ∏ i, G I j i := by
      change F (∏ i, I i) j = ∏ i, F (I i) j
      simp_rw [hmap]
      exact map_prod (Ideal.mapHom ((Pi.evalRingHom A j).comp e.toRingHom)) _ _
    have hbot (j : Fin m) : F ⊥ j = ⊥ := by simp [hmap]
    constructor
    · intro h j
      rw [← hprod, h, hbot]
    · intro h
      apply F.injective
      funext j
      rw [hprod, h, hbot]
  let H : {I : Fin k → Ideal R // (∏ i, I i) = ⊥} ≃
      ((j : Fin m) → {I : Fin k → Ideal (A j) // (∏ i, I i) = ⊥}) :=
    (G.subtypeEquiv hzero).trans Equiv.subtypePiEquivPi
  have hn := Nat.card_congr H
  have hd := Nat.card_congr F
  rw [Nat.card_pi] at hn hd
  unfold ChakrabortyPatraConjecture411.idealZeroProductProbability
  rw [hn, hd]
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_pow]

open Filter
open scoped Topology

private noncomputable def qReal (e k : ℕ) : ℝ :=
  ((k+(e-1)).choose (e-1) : ℝ) / ((e : ℝ)+1)^k

private theorem q_cast (e k : ℕ) : (q e k : ℝ) = qReal e k := by
  simp [q,qReal]

private theorem qReal_nonneg (e k : ℕ) : 0 ≤ qReal e k := by
  unfold qReal
  positivity

private theorem qReal_bound {e k : ℕ} (he : 0 < e) (hk : 1 ≤ k) :
    qReal e k < 1 := by
  classical
  let f : Fin k → Fin (e+1) := fun _ => Fin.last e
  have hf : ¬ (∑ i, (f i).val) < e := by
    simp [f]
    exact Nat.le_mul_of_pos_left _ hk
  have hc := Fintype.card_subtype_lt (p := fun a : Fin k → Fin (e+1) => (∑ i, (a i).val) < e)
    (x := f) hf
  have hcard : Nat.card (NonzeroExponents e k) < (e+1)^k := by
    simpa [Nat.card_eq_fintype_card,NonzeroExponents,Fintype.card_fun] using hc
  rw [exponent_count he] at hcard
  unfold qReal
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hcard

private theorem qReal_scale_lower (e k : ℕ) : 1 ≤ qReal e k * ((e : ℝ)+1)^k := by
  unfold qReal
  rw [div_mul_cancel₀ _ (by positivity : ((e : ℝ)+1)^k ≠ 0)]
  exact_mod_cast (Nat.choose_pos (Nat.le_add_left (e-1) k) :
    1 ≤ (k+(e-1)).choose (e-1))

private theorem qReal_scale_limit {a b : ℕ} (hab : a < b) :
    Tendsto (fun k : ℕ => qReal b k * ((a : ℝ)+1)^k) atTop (𝓝 0) := by
  let r := ((a : ℝ)+1)/((b : ℝ)+1)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < (b : ℝ)+1)).mpr
    have h : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one (b-1) hr0 hr1).comp
    (tendsto_atTop_atTop_of_monotone (monotone_id.add_const (b-1))
      (fun n => ⟨n, Nat.le_add_right _ _⟩))
  let C := r^(b-1)
  have hC : 0 < C := by dsimp [C,r]; positivity
  have hlim' : Tendsto (fun k : ℕ => ((k : ℝ)+(↑(b-1) : ℝ))^(b-1)*r^k) atTop (𝓝 0) := by
    have hh := hlim.div_const C
    rw [zero_div] at hh
    convert hh using 1
    funext k
    simp only [Function.comp_apply, id_eq, Nat.cast_add, pow_add]
    rw [show ((r^k)*r^(b-1)) = ((r^k)*C) by rfl, ← mul_assoc, mul_div_cancel_right₀ _ hC.ne']
  apply squeeze_zero (fun k => mul_nonneg (qReal_nonneg b k) (by positivity)) _ hlim'
  intro k
  unfold qReal
  rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  change ((k+(b-1)).choose (b-1) : ℝ)*r^k ≤ ((k : ℝ)+(↑(b-1) : ℝ))^(b-1)*r^k
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 _)
  exact_mod_cast Nat.choose_le_pow (k+(b-1)) (b-1)

private noncomputable def success (L : List ℕ) (k : ℕ) : ℝ :=
  (L.map (fun e => 1-qReal e k)).prod

private theorem success_bounds (L : List ℕ) (hL : ∀ a ∈ L, 0 < a)
    (k : ℕ) (hk : 1 ≤ k) : 0 ≤ success L k ∧ success L k ≤ 1 := by
  induction L with
  | nil => simp [success]
  | cons a L ih =>
    obtain ⟨h₀,h₁⟩ := ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))
    have hp := qReal_bound (hL a List.mem_cons_self) hk
    have hq := qReal_nonneg a k
    change 0 ≤ (1-qReal a k)*success L k ∧ (1-qReal a k)*success L k ≤ 1
    have hnonneg : 0 ≤ 1-qReal a k := by linarith
    have hle : 1-qReal a k ≤ 1 := by linarith
    exact ⟨mul_nonneg hnonneg h₀, by simpa using mul_le_mul hle h₁ h₀ zero_le_one⟩

private theorem success_deficit_le (L : List ℕ) (hL : ∀ a ∈ L, 0 < a)
    (k : ℕ) (hk : 1 ≤ k) : 1-success L k ≤ (L.map (fun a => qReal a k)).sum := by
  induction L with
  | nil => simp [success]
  | cons a L ih =>
    have hLt : ∀ b ∈ L, 0 < b := fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have h := (success_bounds L hLt k hk).2
    have hp := mul_le_mul_of_nonneg_left h (qReal_nonneg a k)
    have ht := ih hLt
    change 1-(1-qReal a k)*success L k ≤ qReal a k+(L.map (fun a => qReal a k)).sum
    nlinarith only [hp,ht]

private theorem success_deficit_ge (a : ℕ) (L : List ℕ) (hL : ∀ b ∈ L, 0 < b)
    (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) : qReal a k ≤ 1-success (a::L) k := by
  have hp := qReal_bound ha hk
  have ht := (success_bounds L hL k hk).2
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-qReal a k by linarith)
  change qReal a k ≤ 1-(1-qReal a k)*success L k
  linarith

private theorem sum_scale_limit (a : ℕ) (L : List ℕ) (hL : ∀ b ∈ L, a < b) :
    Tendsto (fun k : ℕ => (L.map (fun b => qReal b k)).sum * ((a : ℝ)+1)^k) atTop (𝓝 0) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have h := (qReal_scale_limit (hL b List.mem_cons_self)).add
      (ih (fun d hd => hL d (List.mem_cons_of_mem _ hd)))
    simpa only [zero_add,List.map_cons,List.sum_cons,add_mul] using h

private theorem success_ne_of_min_lt (a : ℕ) (L K : List ℕ)
    (ha : 0 < a) (hL : ∀ b ∈ L, 0 < b) (hK : ∀ b ∈ K, a < b) :
    ¬ ∀ k : ℕ, 2 ≤ k → success (a::L) k = success K k := by
  intro h
  have hlim := sum_scale_limit a K hK
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨k,hk,hlt⟩ := ((eventually_ge_atTop 2).and hev).exists
  have hp : 0 ≤ ((a : ℝ)+1)^k := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (success_deficit_ge a L hL ha k (by omega)) hp
  have h₂ := mul_le_mul_of_nonneg_right (success_deficit_le K
    (fun b hb => ha.trans (hK b hb)) k (by omega)) hp
  rw [h k hk] at h₁
  exact (not_lt_of_ge ((qReal_scale_lower a k).trans (h₁.trans h₂))) hlt

private theorem sorted_eq_of_success (L K : List ℕ) (hL : L.Pairwise (· ≤ ·))
    (hK : K.Pairwise (· ≤ ·)) (hpL : ∀ a ∈ L, 0 < a) (hpK : ∀ a ∈ K, 0 < a)
    (h : ∀ k : ℕ, 2 ≤ k → success L k = success K k) : L = K := by
  induction L generalizing K with
  | nil =>
    cases K with
    | nil => rfl
    | cons b K =>
      exact (success_ne_of_min_lt b K [] (hpK b List.mem_cons_self)
        (fun c hc => hpK c (List.mem_cons_of_mem _ hc)) (by simp)
        (fun k hk => (h k hk).symm)).elim
  | cons a L ih =>
    have ha := hpL a List.mem_cons_self
    have hpLt : ∀ b ∈ L, 0 < b := fun b hb => hpL b (List.mem_cons_of_mem _ hb)
    cases K with
    | nil => exact (success_ne_of_min_lt a L [] ha hpLt (by simp) h).elim
    | cons b K =>
      have hb := hpK b List.mem_cons_self
      have hpKt : ∀ c ∈ K, 0 < c := fun c hc => hpK c (List.mem_cons_of_mem _ hc)
      have hab : a = b := by
        rcases lt_trichotomy a b with hl | hEq | hg
        · exact (success_ne_of_min_lt a L (b::K) ha hpLt
            (fun c hc => by rcases List.mem_cons.mp hc with rfl | hh
                            · exact hl
                            · exact hl.trans_le ((List.pairwise_cons.mp hK).1 c hh)) h).elim
        · exact hEq
        · exact (success_ne_of_min_lt b K (a::L) hb hpKt
            (fun c hc => by rcases List.mem_cons.mp hc with rfl | hh
                            · exact hg
                            · exact hg.trans_le ((List.pairwise_cons.mp hL).1 c hh))
            (fun k hk => (h k hk).symm)).elim
      subst b
      congr 1
      apply ih K (List.pairwise_cons.mp hL).2 (List.pairwise_cons.mp hK).2 hpLt hpKt
      intro k hk
      have hn : 1-qReal a k ≠ 0 := by have := qReal_bound ha (by omega : 1 ≤ k); linarith
      exact mul_left_cancel₀ hn (h k hk)

private def lengthMultiset {m : ℕ} (f : Fin m → ℕ) : Multiset ℕ :=
  (Finset.univ : Finset (Fin m)).val.map f

private theorem count_lengthMultiset {m : ℕ} (f : Fin m → ℕ) (a : ℕ) :
    (lengthMultiset f).count a = Nat.card {i // f i = a} := by
  classical
  rw [lengthMultiset, Multiset.count_map, ← Finset.filter_val, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  change (Finset.univ.filter (fun i => a = f i)).card =
    (Finset.univ.filter (fun i => f i = a)).card
  congr 1
  ext i
  simp [eq_comm]

private theorem match_lengths {m l : ℕ} (f : Fin m → ℕ) (g : Fin l → ℕ)
    (h : lengthMultiset f = lengthMultiset g) :
    m = l ∧ ∃ e : Fin m ≃ Fin l, ∀ i, f i = g (e i) := by
  classical
  have hcard := congrArg Multiset.card h
  have hn : m = l := by simpa [lengthMultiset] using hcard
  have hf (a : ℕ) : Nat.card {i // f i = a} = Nat.card {j // g j = a} := by
    rw [← count_lengthMultiset, ← count_lengthMultiset, h]
  let E (a : ℕ) : {i // f i = a} ≃ {j // g j = a} :=
    Classical.choice (Finite.card_eq.mp (hf a))
  exact ⟨hn, Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩

private theorem factors_of_decomposition {R : Type*} [CommRing R] [Finite R] [IsPrincipalIdealRing R]
    {m : ℕ} (A : Fin m → Type*) [∀ i, CommRing (A i)] [∀ i, Finite (A i)] [∀ i, Nontrivial (A i)]
    (hA : ∀ i (I J : Ideal (A i)), I ≤ J ∨ J ≤ I) (e : R ≃+* ((i : Fin m) → A i)) :
    let f i := ChakrabortyPatraConjecture411.loewyLength (A i)
    (∀ i, 0 < f i) ∧ ∀ k : ℕ,
      success (lengthMultiset f).sort k = (ChakrabortyPatraConjecture411.idealZeroProductProbability R k : ℝ) := by
  classical
  let f (i : Fin m) := ChakrabortyPatraConjecture411.loewyLength (A i)
  have localRing (i : Fin m) : IsLocalRing (A i) := local_of_chain _ (hA i)
  have principal (i : Fin m) : IsPrincipalIdealRing (A i) :=
    IsPrincipalIdealRing.of_surjective ((Pi.evalRingHom A i).comp e.toRingHom)
      ((Function.surjective_eval i).comp e.surjective)
  refine ⟨fun i => (loewy_spec (A i)).1, fun k => ?_⟩
  have factor (i : Fin m) :
      (ChakrabortyPatraConjecture411.idealZeroProductProbability (A i) k : ℝ) = 1-qReal (f i) k := by
    have ht := nonzero_probability (A := A i) k
    have ht' : (1 : ℚ) - ChakrabortyPatraConjecture411.idealZeroProductProbability (A i) k = q (f i) k := ht
    have hh := congrArg (fun r : ℚ => (r : ℝ)) ht'
    rw [Rat.cast_sub, Rat.cast_one, q_cast] at hh
    linarith
  change success (lengthMultiset f).sort k = _
  unfold success
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq, lengthMultiset,
    Multiset.map_map]
  change (∏ i, (1-qReal (f i) k)) = _
  rw [product_probability A e k, Rat.cast_prod]
  simp_rw [factor]

theorem wishpool_solution : wishpool_target_prop := by
  intro R S _ _ _ _ _ _ m l A B _ _ _ _ _ _ hA hB eR eS h
  let f (i : Fin m) := ChakrabortyPatraConjecture411.loewyLength (A i)
  let g (j : Fin l) := ChakrabortyPatraConjecture411.loewyLength (B j)
  obtain ⟨hpA,hf⟩ := factors_of_decomposition A hA eR
  obtain ⟨hpB,hg⟩ := factors_of_decomposition B hB eS
  have hp {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
      ∀ a ∈ (lengthMultiset w).sort, 0 < a := by
    intro a ha
    rw [Multiset.mem_sort, lengthMultiset, Multiset.mem_map] at ha
    obtain ⟨i,_,rfl⟩ := ha
    exact hw i
  have hs := sorted_eq_of_success (lengthMultiset f).sort (lengthMultiset g).sort
    (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _) (hp f hpA) (hp g hpB)
    (fun k hk => by rw [hf k,hg k,h k hk])
  have he := congrArg (fun s : List ℕ => (s : Multiset ℕ)) hs
  simp only [Multiset.sort_eq] at he
  exact match_lengths f g he
