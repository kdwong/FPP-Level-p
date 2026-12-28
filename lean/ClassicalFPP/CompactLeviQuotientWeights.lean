import ClassicalFPP.CompactChamberHalfSum
import ClassicalFPP.CompactLeviQuotientSplit
import ClassicalFPP.RelativeExteriorPair
import ClassicalFPP.ExteriorGradingSpectrum
import ClassicalFPP.OppositeInducedRadicalCohomology

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct Classical

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K⁺" => P.k.comap Q.u.incl
local notation "K⁻" => Q.compactOppositeNilradical
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "H" => Q.compactLeviTangent hC
local notation "Pₖ" => Q.compactLieAtLeviGroup hC
local notation "Pₗ" => Q.compactLeviTangentPair hC hB
local notation "W" => P.k ⧸ (H).toSubmodule
local notation "q" => (H).toSubmodule.mkQ
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "c" => quotientAdjointComodule H Pₖ Pₗ hi hB
local notation "S" => Finset.univ.filter (fun α : D.h.root ↦ 0 < (α.1 C.compactGrading).re)
local notation "a" => fun α : ↥(S) ↦ α.val.1.toLinear

private theorem differential_of_eigenvector_image
    {A V U : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V]
    [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A U]
    (t : AlgebraicGroupLieAlgebra ℂ A) (f : Hom ℂ A V U) (v : V) (r : ℂ)
    (h : lieAction (B := A) V t v = r • v) :
    lieAction (B := A) U t (f v) = r • f v :=
  (RationalComodule.differential_natural t f v).trans
    ((congrArg (fun z : V ↦ f z) h).trans (f.toLinearMap.map_smul r v))

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weights of the compact relative quotient occur in pairs. Its
positive weights are the compact radical roots, and its negative
weights are their negatives, with matching multiplicities. -/
theorem exists_compactLeviQuotient_weightBasis :
    letI := c
    ∃ b : Module.Basis (↥(S) ⊕ ↥(S)) ℂ W,
      ∀ (j : ↥(S) ⊕ ↥(S)) (T : D.h),
        lieAction (B := B) W (C.tangent T) (b j) =
          (Sum.elim a (fun i ↦ -a i) j) T • b j := by
  classical
  letI := c
  let positiveCoaction := Q.compactRadicalComodule hC hB
  let negativeCoaction := Q.compactOppositeRadicalCoaction hC hB
  letI : TauCeti.Comodule ℂ B K⁺ := positiveCoaction
  letI : TauCeti.Comodule ℂ B K⁻ := negativeCoaction
  letI := finiteDual positiveCoaction hB
  letI := (Pₖ).adjoint
  obtain ⟨bPos, hbPos⟩ := C.exists_compactRadicalRootBasis
  let jPos : Hom ℂ B K⁺ P.k :=
    ⟨Q.compactRadicalCompactIncl.toLinearMap, Q.compactRadicalComodule_inclusion hC hB⟩
  letI : TauCeti.Comodule ℂ B (Q.oppositeParabolic.comap P.k.incl) :=
    (Q.compactOppositeParabolicPair hC hB).adjoint
  let includeOppositeRadical : Hom ℂ B K⁻ (Q.oppositeParabolic.comap P.k.incl) :=
    ⟨(K⁻).incl.toLinearMap, Q.compactOppositeNilradicalIncl_colinear hC hB⟩
  let includeOppositeParabolic : Hom ℂ B (Q.oppositeParabolic.comap P.k.incl) P.k :=
    ⟨(Q.oppositeParabolic.comap P.k.incl).incl.toLinearMap,
      Q.compactOppositeParabolicPair_adjoint hC hB⟩
  let jNeg := includeOppositeParabolic.comp includeOppositeRadical
  let e := Q.compactOppositeNilradicalKillingEquiv
  let J : Hom ℂ B K⁻ (Module.Dual ℂ K⁺) :=
    ⟨e.toLinearMap, Q.compactOppositeNilradicalKillingEquiv_colinear hC hB⟩
  let bNeg := bPos.dualBasis.map e.symm
  have ht (T : D.h) : (Pₖ).inclusion (C.tangent T) = (T : P.k) := by
    apply Subtype.ext
    exact (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) (C.tangent T)).trans
      ((DFunLike.congr_fun Q.levi_inclusion (C.tangent T)).symm.trans (C.tangent_eq T))
  have hp (i : ↥(S)) (T : D.h) :
      lieAction (B := B) K⁺ (C.tangent T) (bPos i) = a i T • bPos i := by
    have hinj : Function.Injective jPos := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : P.k ↦ (z : 𝔤)) h
    apply hinj
    have hd := differential_natural (C.tangent T) jPos (bPos i)
    change lieAction (B := B) P.k (C.tangent T) (jPos (bPos i)) =
      jPos (lieAction (B := B) K⁺ (C.tangent T) (bPos i)) at hd
    have hdiff : lieAction (B := B) P.k (C.tangent T) (jPos (bPos i)) =
        ⁅(Pₖ).inclusion (C.tangent T), jPos (bPos i)⁆ :=
      Q.compactLieAtLeviGroup_adjoint_differential hC (C.tangent T) (jPos (bPos i))
    have hbr : ⁅(T : P.k), jPos (bPos i)⁆ = (a i T) • jPos (bPos i) := by
      apply Subtype.ext
      change ⁅((T : P.k) : 𝔤), ((bPos i).val : 𝔤)⁆ =
        (i.val.1 T) • ((bPos i).val : 𝔤)
      rw [← C.include_eq]
      exact hbPos i T
    exact hd.symm.trans (hdiff.trans ((congrArg (fun x : P.k ↦ ⁅x, jPos (bPos i)⁆) (ht T)).trans
      (hbr.trans (jPos.toLinearMap.map_smul (a i T) (bPos i)).symm)))
  have hd (i : ↥(S)) (T : D.h) :
      lieAction (B := B) (Module.Dual ℂ K⁺) (C.tangent T) (bPos.dualBasis i) =
        -(a i T) • bPos.dualBasis i := by
    apply bPos.ext
    intro k
    refine (finiteDual_differential positiveCoaction hB (C.tangent T)
      (bPos.dualBasis i) (bPos k)).trans ?_
    change -(bPos.dualBasis i) (lieAction (B := B) K⁺ (C.tangent T) (bPos k)) =
      (-(a i T) • bPos.dualBasis i) (bPos k)
    rw [hp, map_smul]
    by_cases h : i = k
    · subst k
      rw [LinearMap.smul_apply, neg_smul]
    · simp [Module.Basis.dualBasis_apply_self, h]
  have hm (i : ↥(S)) (T : D.h) :
      lieAction (B := B) K⁻ (C.tangent T) (bNeg i) = -(a i T) • bNeg i := by
    apply e.injective
    have hn := (differential_natural (C.tangent T) J (bNeg i)).symm
    change e (lieAction (B := B) K⁻ (C.tangent T) (bNeg i)) =
      lieAction (B := B) (Module.Dual ℂ K⁺) (C.tangent T) (e (bNeg i)) at hn
    have he : e (bNeg i) = bPos.dualBasis i := e.apply_symm_apply (bPos.dualBasis i)
    exact hn.trans ((congrArg (lieAction (B := B) (Module.Dual ℂ K⁺) (C.tangent T)) he).trans
      ((hd i T).trans ((congrArg (fun v ↦ -(a i T) • v) he.symm).trans (e.map_smul _ _).symm)))
  let j : Hom ℂ B P.k W := ⟨q, by
    apply colinear_of_algebraicPoints hB
    intro p x
    exact (atPoint_quotientAdjoint H Pₖ Pₗ hi hB p x).symm⟩
  let eQ : (K⁺ × K⁻) ≃ₗ[ℂ] W := Q.compactLeviQuotientSplit hC
  let b : Module.Basis (↥(S) ⊕ ↥(S)) ℂ W := (bPos.prod bNeg).map eQ
  refine ⟨b, ?_⟩
  intro i T
  cases i with
  | inl k =>
    let m : Hom ℂ B K⁺ W := j.comp jPos
    have hpair : bPos.prod bNeg (.inl k) = (bPos k, (0 : K⁻)) :=
      Module.Basis.prod_apply bPos bNeg (.inl k)
    have he : b (.inl k) = m (bPos k) := by
      calc
        b (.inl k) = eQ (bPos.prod bNeg (.inl k)) := rfl
        _ = eQ (bPos k, 0) := congrArg eQ hpair
        _ = q (Q.compactRadicalCompactIncl (bPos k) + ((0 : K⁻).val.val : P.k)) :=
          Q.compactLeviQuotientSplit_apply hC (bPos k) 0
        _ = m (bPos k) := congrArg q (add_zero (Q.compactRadicalCompactIncl (bPos k)))
    let d₀ : Module.End ℂ W := lieAction (B := B) W (C.tangent T)
    change d₀ (b (.inl k)) = a k T • b (.inl k)
    calc
      d₀ (b (.inl k)) = d₀ (m (bPos k)) := congrArg d₀ he
      _ = a k T • m (bPos k) :=
        differential_of_eigenvector_image (C.tangent T) m (bPos k) (a k T) (hp k T)
      _ = a k T • b (.inl k) := congrArg (fun z : W ↦ a k T • z) he.symm
  | inr k =>
    let m : Hom ℂ B K⁻ W := j.comp jNeg
    have hpair : bPos.prod bNeg (.inr k) = ((0 : K⁺), bNeg k) :=
      Module.Basis.prod_apply bPos bNeg (.inr k)
    have he : b (.inr k) = m (bNeg k) := by
      calc
        b (.inr k) = eQ (bPos.prod bNeg (.inr k)) := rfl
        _ = eQ (0, bNeg k) := congrArg eQ hpair
        _ = q (Q.compactRadicalCompactIncl (0 : K⁺) + ((bNeg k).val.val : P.k)) :=
          Q.compactLeviQuotientSplit_apply hC 0 (bNeg k)
        _ = q ((bNeg k).val.val : P.k) :=
          congrArg q ((congrArg (fun x : P.k ↦ x + (bNeg k).val.val)
            (Q.compactRadicalCompactIncl.map_zero)).trans (zero_add _))
        _ = m (bNeg k) := rfl
    let d₀ : Module.End ℂ W := lieAction (B := B) W (C.tangent T)
    change d₀ (b (.inr k)) = -(a k T) • b (.inr k)
    calc
      d₀ (b (.inr k)) = d₀ (m (bNeg k)) := congrArg d₀ he
      _ = -(a k T) • m (bNeg k) :=
        differential_of_eigenvector_image (C.tangent T) m (bNeg k) (-(a k T)) (hm k T)
      _ = -(a k T) • b (.inr k) := congrArg (fun z : W ↦ -(a k T) • z) he.symm

private theorem paired_exterior_weightBasis
    {B' V' H' R : Type u} [CommRing B'] [HopfAlgebra ℂ B']
    [AddCommGroup V'] [Module ℂ V'] [Fintype R]
    (cV : TauCeti.Comodule ℂ B' V') (t : H' → AlgebraicGroupLieAlgebra ℂ B')
    (w : R → H' → ℂ) (trace : H' → ℂ) (degree : ℕ)
    (htrace : ∀ x, trace x = ∑ i : R, w i x)
    (hdegree : Fintype.card R = degree)
    (b : Module.Basis (R ⊕ R) ℂ V')
    (hb : ∀ (i : R ⊕ R) (x : H'),
      letI := cV
      lieAction (B := B') V' (t x) (b i) = Sum.elim (fun j ↦ w j x) (fun j ↦ -w j x) i • b i)
    (n : ℕ) :
    letI := exteriorPowerComodule cV n
    ∃ (L : Type u) (e : Module.Basis L ℂ (⋀[ℂ]^n V'))
      (omitted negative : L → Finset R),
      (∀ j, n + (omitted j).card = degree + (negative j).card) ∧
      ∀ (j : L) (x : H'),
        lieAction (B := B') (⋀[ℂ]^n V') (t x) (e j) =
          (trace x - (∑ i ∈ omitted j, w i x) - (∑ i ∈ negative j, w i x)) • e j := by
  classical
  letI := cV
  letI := exteriorPowerComodule cV n
  let L := R ⊕ R
  letI : LinearOrder L := LinearOrder.lift' (Fintype.equivFin L) (Fintype.equivFin L).injective
  let e := b.exteriorPower n
  let omitted (s : Set.powersetCard L n) := Finset.univ \ s.val.toLeft
  let negative (s : Set.powersetCard L n) := s.val.toRight
  refine ⟨_, e, omitted, negative, ?_, ?_⟩
  · intro s
    have ho := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s.val.toLeft)
    rw [Finset.card_univ, hdegree] at ho
    have hn := Finset.card_toLeft_add_card_toRight (u := s.val)
    have hcard : s.val.card = n := s.property
    change n + (Finset.univ \ s.val.toLeft).card = degree + s.val.toRight.card
    omega
  · intro s x
    let d : L → ℂ := Sum.elim (fun i ↦ w i x) (fun i ↦ -w i x)
    let A := lieAction (B := B') V' (t x)
    have hd (i : L) : A (b i) = d i • b i := hb i x
    have he : lieAction (B := B') (⋀[ℂ]^n V') (t x) (e s) =
        (∑ i ∈ s.val, d i) • e s :=
      (LinearMap.congr_fun (differential_exteriorPower cV (t x) n) (e s)).trans
        (exteriorAction_eigenbasis A b d hd n s)
    refine he.trans (congrArg (fun z : ℂ ↦ z • e s) ?_)
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, htrace]
    simp only [d, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    have hsum := Finset.sum_sdiff (f := fun i : R ↦ w i x) (Finset.subset_univ s.val.toLeft)
    change _ = _ - (∑ i ∈ Finset.univ \ s.val.toLeft, w i x) - (∑ i ∈ s.val.toRight, w i x)
    rw [← hsum, add_sub_cancel_left]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A weight in the relative exterior coefficient is the weight of
the positive compact determinant minus the sum of the omitted
positive roots and the sum of the roots selected with negative sign. -/
theorem exists_compactLeviQuotientExterior_weightBasis_with_degree (n : ℕ) :
    letI := exteriorPowerComodule (c) n
    ∃ (J : Type u) (b : Module.Basis J ℂ (⋀[ℂ]^n W))
      (omitted negative : J → Finset ↥(S)),
      (∀ j, n + (omitted j).card = Q.degree + (negative j).card) ∧
      ∀ (j : J) (T : D.h),
        lieAction (B := B) (⋀[ℂ]^n W) (C.tangent T) (b j) =
          (Q.compactRadicalTrace hC hB (C.tangent T) -
            (∑ α ∈ omitted j, α.val.1 T) - (∑ α ∈ negative j, α.val.1 T)) • b j := by
  classical
  obtain ⟨b, hb⟩ := C.exists_compactLeviQuotient_weightBasis
  obtain ⟨b₀, _⟩ := C.exists_compactRadicalRootBasis
  have hdegree : Fintype.card ↥(S) = Q.degree := by
    rw [← Module.finrank_eq_card_basis b₀, Q.compactRadical_finrank_eq_degree]
  have htrace (T : D.h) : Q.compactRadicalTrace hC hB (C.tangent T) = ∑ α : ↥(S), α.val.1 T :=
    (C.compactRadical_trace_cartan T).trans (Finset.sum_attach (S) (fun α : D.h.root ↦ α.1 T)).symm
  have hb' (i : ↥(S) ⊕ ↥(S)) (T : D.h) :
      letI := c
      lieAction (B := B) W (C.tangent T) (b i) =
        Sum.elim (fun α : ↥(S) ↦ α.val.1 T) (fun α : ↥(S) ↦ -α.val.1 T) i • b i := by
    cases i with
    | inl α => exact hb (.inl α) T
    | inr α => exact hb (.inr α) T
  exact paired_exterior_weightBasis (c) C.tangent (fun α : ↥(S) ↦ fun T ↦ α.val.1 T)
    (fun T ↦ Q.compactRadicalTrace hC hB (C.tangent T)) Q.degree htrace hdegree b hb' n

set_option maxHeartbeats 1200000 in
/-- The weight basis with its two sets of exterior roots. -/
theorem exists_compactLeviQuotientExterior_weightBasis (n : ℕ) :
    letI := exteriorPowerComodule (c) n
    ∃ (J : Type u) (b : Module.Basis J ℂ (⋀[ℂ]^n W))
      (omitted negative : J → Finset ↥(S)),
      ∀ (j : J) (T : D.h),
        lieAction (B := B) (⋀[ℂ]^n W) (C.tangent T) (b j) =
          (Q.compactRadicalTrace hC hB (C.tangent T) -
            (∑ α ∈ omitted j, α.val.1 T) - (∑ α ∈ negative j, α.val.1 T)) • b j := by
  obtain ⟨J, b, om, neg, _, hb⟩ := C.exists_compactLeviQuotientExterior_weightBasis_with_degree n
  exact ⟨J, b, om, neg, hb⟩

end ClassicalFPP.BottomLayerCartan
