import AlgebraicFPP.HCLeviMultiplicityTransfer
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SelectedCompactTypeHom
import ClassicalFPP.RightBottomLayerTensorLift

/-! The invariant pairing on the spaces of compact intertwiners in the selected quotient. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory Opposite ClassicalFPP.ABPTV Langlands.RealCoveringGroups ClassicalFPP.PairHecke
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair) (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [pO : EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [pL : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "bottom" => Q.rightCohomologicalInductionBottomLayerMap hC Z hB
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
variable (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)

local notation "QT[" T "]" => Q.CompactOppositeNilradicalCoinvariants hC hB
  (Q.compactOppositeTypeCoefficient hC hB T)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local instance copySignatureTypeFinite (T : Representations.{u} (P.compactLiePair hC))
    [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (Q.compactOppositeTypeCoefficient hC hB T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance copySignatureQuotientAddGroup (T : Representations.{u} (P.compactLiePair hC)) : AddCommGroup (QT[T]) := Submodule.Quotient.addCommGroup _
local instance copySignatureSourceAddGroup : AddCommGroup (U) := TensorProduct.addCommGroup
local instance copySignatureQuotientCoaction (T : Representations.{u} (P.compactLiePair hC)) : TauCeti.Comodule ℂ B (QT[T]) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB
    (Q.compactOppositeTypeCoefficient hC hB T)
local instance copySignatureSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "M[" T "]" => TauCeti.Comodule.Hom ℂ B (QT[T]) (U)
local instance copySignatureMultiplicityAddGroup (T : Representations.{u} (P.compactLiePair hC)) : AddCommGroup (M[T]) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "ev[" T "]" => evaluation (A := B) («U» := (QT[T])) (V := (U))
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

section

variable (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
  (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)

local notation "ℓ" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hℓ" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "hℓ₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "Phi" => Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
  S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ ℓ hℓ hℓ₁
local notation "s" => Q.compactBottomLayerQuotientSection hC hB T hreal bT hp
local notation "rLift" => Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp

/-- A Levi intertwiner determines a compact intertwiner into the entire
bottom layer. On the orthogonal section this is the Levi tensor lift. -/
theorem exists_bottomLayer_intertwiner_map (E₀ : BK ≅ RK) :
    ∃ a : (M[T]) →ₗ[ℂ] (T ⟶ (ResK).obj (X)),
      (∀ f v, linearMap (a f) v ∈ LinearMap.range (linearMap (bottom))) ∧
      ∀ f w, linearMap (a f) ((s) w) = rLift E₀ (f ⊗ₜ[ℂ] w) := by
  let g : ((BK).obj (UM)) ⟶ (ResK).obj (X) := E₀.hom.app (UM) ≫ bottom
  let post := (((linearCoyoneda ℂ _).obj (op T)).map g).hom
  refine ⟨post.comp (Phi).inv.hom, ?_, ?_⟩
  · intro f v
    exact ⟨linearMap (E₀.hom.app (UM)) (linearMap ((Phi).inv f) v), rfl⟩
  intro f w
  let L := Q.compactBottomLayerLeviTensorEvaluation D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T
  have he : L (TensorProduct.map (LinearMap.id : (M[T]) →ₗ[ℂ] (M[T])) (s)
      (f ⊗ₜ[ℂ] w)) = linearMap ((Phi).inv f) ((s) w) := by
    exact (congrArg L
      (TensorProduct.map_tmul (LinearMap.id : (M[T]) →ₗ[ℂ] (M[T])) (s) f w)).trans
      (Q.compactBottomLayerLeviTensorEvaluation_tmul
        D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T f ((s) w))
  exact (congrArg (linearMap g) he).symm

theorem compactBottomLayerQuotientSection_injective : Function.Injective (s) := by
  have aux {V : Type u} [AddCommGroup V] [Module ℂ V] (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
      (D : Submodule ℂ V) (hd : IsCompl D (D.orthogonalBilin b)) :
      Function.Injective (hermitianQuotientSection b D hd) :=
    (show Function.LeftInverse D.mkQ (hermitianQuotientSection b D hd) from
      hermitianQuotientSection_mkQ b D hd).injective
  unfold compactBottomLayerQuotientSection
  exact aux _ _ _

end

local notation "Y₀[" Y "]" => ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y

/-- The compact action on the selected quotient supplies a positive definite
reference form on the compact type and hence its multiplicity form. -/
theorem exists_selectedMultiplicityForm
    {Y : Langlands.HarishChandra.HC.{u} ρX.pair}
    (H : (Y₀[Y]).InvariantHermitianForm γP)
    (δ : CompactType A₀)
    (bT : (P.compactTypePairLift hC δ).InvariantHermitianForm
      (P.compactLiePairConjugation hC hreal))
    (hp : ∀ t : (P.compactTypePairLift hC δ).V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    ∃ n, IsMultiplicityForm (typeEvaluation δ.action (Y₀[Y]).coaction) H.toForm n := by
  let T := P.compactTypePairLift hC δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  have ht : T.coaction = transport δ.action e :=
    P.compactRationalModule_coaction hC (transport δ.action e)
  refine multiplicityForm_of_transport δ.action T.coaction (Y₀[Y]).coaction e ht H.toForm ?_
  exact exists_multiplicityForm (γP).coordinate hC T.coaction (Y₀[Y]).coaction
    ⟨(P.compactTypePairLift_irreducible hC δ).1, P.compactTypePairLift_simple hC δ⟩
    bT.toForm bT.hermitian hp H.toForm bT.compactInvariant H.compactInvariant

variable {Y : Langlands.HarishChandra.HC.{u} ρX.pair}
  (F : ABPTV.BottomLayerSubquotient Q Z Y)
  (H : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).InvariantHermitianForm
    (P.pairCoordinatesConjugation hreal))

local notation "E[" τ "]" => ABPTV.typeEvaluation (τ).action Z.coaction
local notation "V[" δ "]" => ABPTV.typeEvaluation (δ).action (Y₀[Y]).coaction
local notation "N[" τ "]" => linearIntertwiners (τ).action Z.coaction
local notation "T[" δ "]" => P.compactTypePairLift hC δ

/-- When the chosen compact type lifts to the selected submodule with full
multiplicity, its copies carry the comparison pairing. -/
def HasSelectedMultiplicityComparison (τ : LeviCompactType B) (δ : CompactType A₀) : Prop :=
  Function.Surjective (fun j : (T[δ]) ⟶ (ResK).obj F.source ↦ j ≫ (ResK).map F.inclusion) →
    MultiplicityTransfer (E[τ]) (V[δ]) bZ.toForm H.toForm (F.bottomLayerImage hC hB) ∧
      ∃ n, IsMultiplicityForm (V[δ]) H.toForm n

/-- A compact map which has the required pairing on the type section yields
the same pairing on the multiplicity spaces in the selected quotient. -/
private theorem transfer_of_compact_intertwiners (τ : LeviCompactType B) (δ : CompactType A₀)
    (i : (Fin τ.dim → ℂ) →ₗ[ℂ] (T[δ]).V) (hi : Function.Injective i)
    (a : (N[τ]) →ₗ[ℂ] ((T[δ]) ⟶ (ResK).obj (X)))
    (ha : ∀ f v, linearMap (a f) v ∈ LinearMap.range (linearMap (bottom)))
    (j : (N[τ]) → (Fin τ.dim → ℂ) → F.source.V)
    (hj : ∀ f v, linearMap F.inclusion (j f v) = linearMap (a f) (i v))
    (c : ℝ) (hc : 0 < c)
    (hpair : ∀ f g v w, H.toForm (linearMap F.quotient (j f v)) (linearMap F.quotient (j g w)) =
      (c : ℂ) * bZ.toForm ((E[τ]) f v) ((E[τ]) g w))
    (hsurj : Function.Surjective (fun j : (T[δ]) ⟶ (ResK).obj F.source ↦ j ≫ (ResK).map F.inclusion)) :
    MultiplicityTransfer (E[τ]) (V[δ]) bZ.toForm H.toForm (F.bottomLayerImage hC hB) := by
  let T := T[δ]
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  let K := (linearCoyoneda ℂ _).obj (op T)
  let inc := (K.map ((ResK).map F.inclusion)).hom
  let quo := (K.map ((ResK).map F.quotient)).hom
  let out := (BottomLayerCartan.compactLiftHomEquivOfPoints (P := P) δ hC
    (Y₀[Y])).toLinearMap.comp quo
  have hout (y : T ⟶ (ResK).obj F.source) (v : Fin δ.dim → ℂ) :
      (V[δ]) (out y) v = linearMap F.quotient (linearMap y (e.symm v)) := rfl
  have hinc (f) (y : T ⟶ (ResK).obj F.source) (hy : inc y = a f) (v : T.V) :
      linearMap F.inclusion (linearMap y v) = linearMap (a f) v :=
    LinearMap.congr_fun (congrArg linearMap hy) v
  let u := e.toLinearMap.comp i
  have hvalue (f) (y : T ⟶ (ResK).obj F.source) (hy : inc y = a f) (v) :
      (V[δ]) (out y) (u v) = linearMap F.quotient (j f v) := by
    rw [hout]
    apply congrArg (linearMap F.quotient)
    apply F.injective
    change linearMap F.inclusion (linearMap y (e.symm (e (i v)))) = _
    rw [e.symm_apply_apply, hinc f y hy, hj]
  refine multiplicityTransfer_of_lift (E[τ]) (V[δ]) bZ.toForm H.toForm
    (F.bottomLayerImage hC hB) u (e.injective.comp hi) inc out a hsurj c hc ?_ ?_
  · intro f y hy v
    refine ⟨linearMap y (e.symm v), ?_, (hout y v).symm⟩
    change linearMap F.inclusion (linearMap y (e.symm v)) ∈ LinearMap.range (linearMap (bottom))
    rw [hinc f y hy]
    exact ha f (e.symm v)
  intro f g y z hy hz v w
  rw [hvalue f y hy, hvalue g z hz]
  exact hpair f g v w

set_option maxHeartbeats 1850000 in
/-- The coefficient identity on a lifted tensor determines the transfer on
copies. The normalizing scalar is the positive ratio of the dimensions of
the coinvariants and of the original compact type. -/
theorem selectedMultiplicityComparison_of_tensorLift
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    (E₀ : BK ≅ RK) (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (δ : CompactType A₀)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (bT : (T[δ]).InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hp : ∀ t : (T[δ]).V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    let T := T[δ]
    let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
    letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
    ∀ j : (M[T]) ⊗[ℂ] (QT[T]) →ₗ[ℂ] F.source.V,
      (∀ x, linearMap F.inclusion (j x) =
        Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin hC hB
          i₀ h₀ j₀ hj₀ Z T hreal bT hp E₀ x) →
      (∀ x y, H.toForm (linearMap F.quotient (j x)) (linearMap F.quotient (j y)) =
        ((Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
          (bS) ((ev[T]) x) ((ev[T]) y)) →
      Q.HasSelectedMultiplicityComparison hC hB Z hreal bZ F H τ δ := by
  intro T e
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  refine fun j hj hpair hsurj ↦ ?_
  refine ⟨?_, exists_selectedMultiplicityForm (P := P) (Y := Y) hC hreal H δ bT hp⟩
  have hT := P.compactTypePairLift_irreducible hC δ
  obtain ⟨x, hx, hcart, hpos⟩ := P.compactTypePairLift_highest hC d δ _ hδ
  obtain ⟨u, m, hm⟩ := C.exists_leviMultiplicity_evaluation Z T φ bZ τ ξ hτ hT x hx hcart hpos
  obtain ⟨a, ha, hval⟩ := Q.exists_bottomLayer_intertwiner_map
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal T bT hp E₀
  let s := Q.compactBottomLayerQuotientSection hC hB T hreal bT hp
  have hs : Function.Injective s := Q.compactBottomLayerQuotientSection_injective hC hB hreal T bT hp
  letI : Nontrivial T.V := hT.1
  letI : Nontrivial (QT[T]) := (Q.compactType_nilradicalCoinvariants_simple_of_connected
    hC hB T C.ambientConnected hT hreal bT hp).1
  letI : FiniteDimensional ℂ (QT[T]) := by
    change FiniteDimensional ℂ (T.V ⧸ _)
    infer_instance
  let c := (Module.finrank ℂ (QT[T]) : ℝ) / (Module.finrank ℂ T.V : ℝ)
  have hc : 0 < c := div_pos (Nat.cast_pos.mpr Module.finrank_pos)
    (Nat.cast_pos.mpr Module.finrank_pos)
  refine Q.transfer_of_compact_intertwiners hC hB Z hreal bZ F H τ δ
    (s.comp u.toLinearMap) (hs.comp u.injective) (a.comp m.toLinearMap)
    (fun f ↦ ha (m f)) (fun f v ↦ j (m f ⊗ₜ[ℂ] u v)) ?_ c hc ?_ hsurj
  · intro f v
    exact (hj _).trans (hval (m f) (u v)).symm
  intro f g v w
  rw [hpair, hm]
  simp only [c, Complex.ofReal_div, Complex.ofReal_natCast]

end ClassicalFPP.ProperThetaStableParabolic
