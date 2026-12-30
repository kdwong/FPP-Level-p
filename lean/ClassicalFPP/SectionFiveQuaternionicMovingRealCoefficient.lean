import ClassicalFPP.SectionFiveQuaternionicMovingActionDetection
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair

/-! The actual evaluated noncompact action along the quaternionic deformation. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

open Representation in
private theorem real_detecting_of_tensor_component
    {K g U V L F : Type} [Group K] [AddCommGroup g] [Module ℝ g]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup L] [Module ℂ L] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (τ : Representation ℂ K F) (α : Representation ℂ K (ℂ ⊗[ℝ] g))
    (μ : Representation ℂ K U) (β : Representation ℂ K L) (ρ : Representation ℂ K V)
    [IsIrreducible τ] [IsSemisimpleRepresentation ρ]
    (j : μ.IntertwiningMap ρ) (D : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ V)
    (hD : ∀ k X u, ρ k (D X u) = D (α k X) (ρ k u))
    (f : τ.IntertwiningMap (μ.tprod β)) (i : β.IntertwiningMap α)
    (hne : ((TensorProduct.lift D).comp ((TensorProduct.map i.toLinearMap j.toLinearMap).comp
      (TensorProduct.comm ℂ U L).toLinearMap)).comp f.toLinearMap ≠ 0)
    (b : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hbp : ∀ x ≠ 0, 0 < (b x x).re) (hbi : ∀ k x y, b (τ k x) (τ k y) = b x y)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : H.IsSymm)
    (hp : ∀ x ≠ 0, 0 < (H x x).re) (hi : ∀ k x y, H (ρ k x) (ρ k y) = H x y) :
    ∃ (X : g) (u : isotypic μ ρ) (w : isotypic τ ρ), H w (D (1 ⊗ₜ[ℝ] X) u) ≠ 0 := by
  let T := SectionThree.algebraicCompactDirectionTensorMap ρ μ j α D hD
  let Q := (i.rTensor μ).comp (Representation.TensorProduct.comm μ β).toIntertwiningMap
  let J := Q.comp f
  let M := (TensorProduct.lift D).comp ((TensorProduct.map i.toLinearMap j.toLinearMap).comp
    (TensorProduct.comm ℂ U L).toLinearMap)
  have he : T.toLinearMap.comp Q.toLinearMap = M := by
    apply TensorProduct.ext'
    intro u X
    rfl
  have h₀ : ∃ x : isotypic τ (α.tprod μ), T x ≠ 0 := by
    by_contra h
    have hz (t : F) : T (J t) = 0 :=
      not_ne_iff.mp (fun hn ↦ h ⟨⟨J t, ⟨J ⊗ₜ[ℂ] t, rfl⟩⟩, hn⟩)
    exact hne (LinearMap.ext fun t ↦ (LinearMap.congr_fun he (f t)).symm.trans (hz t))
  exact exists_real_detecting_coefficient_of_evaluated_tensor τ α μ ρ j D T (fun _ _ ↦ rfl)
    (LinearMap.id : V →ₗ[ℂ] V) h₀ b hb hbp hbi H hs hp hi

private local instance (p q : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (p q : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
variable (n m : ℕ)
local notation "s" => n + 1
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "Coord" => quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
local notation "Z" μ => quaternionicResidualOrdinarySymmetricCoefficient s m μ
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  isKilling_complexification
    (L := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s)))
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m (quaternionicResidualRegularParameters s)
private local instance sourceCoordinateCommRing : CommRing A := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ A := inferInstance
private local instance sourceCoordinateModule : Module ℂ A := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ A := inferInstance
variable (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)))
local notation "U" => (Fin δ.dim → ℂ)
private local instance sourceTypeComodule : TauCeti.Comodule ℂ A U := δ.action
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s)
local notation "χ" => quaternionicResidualOrdinaryStandardParameters s m
local notation "S" μ:max x:max => (((N).parameterFunctor (χ μ x) (P).preservesBracket).obj (Z μ))
local notation "g₀" => quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
local notation "g" => ℂ ⊗[ℝ] g₀

private local instance noncompactComodule : TauCeti.Comodule ℂ A (P).p :=
  (P).noncompactAdjointComodule (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
private local instance originalTensorComodule : TauCeti.Comodule ℂ A (U ⊗[ℂ] (P).p) :=
  TauCeti.Comodule.tensor ℂ A U (P).p

section OriginalCompactReference

set_option maxHeartbeats 1580000
set_option synthInstance.maxHeartbeats 100000

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open AlgebraicGeometry CategoryTheory Scheme Langlands.AlgebraicGeometry Representation MeasureTheory
open scoped Manifold ContDiff CategoryTheory.MonObj

local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "X[" r "]" => Spec (CommRingCat.of R[r])
local notation "K[" r "]" => points ℝ X[r] ℝ

private local instance referenceDomainGroup
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (r : Representation ℂ G V) (N₁ : Subrepresentation r) : AddCommGroup N₁.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N₁.toSubmodule

private local instance referencePointTopology (r : ℕ) : TopologicalSpace K[r] :=
  realPointsTopology X[r]
private local instance referencePointTopologicalGroup (r : ℕ) : IsTopologicalGroup K[r] :=
  realPoints_isTopologicalGroup (G := X[r])
private local instance referencePointT2 (r : ℕ) : T2Space K[r] := realPoints_t2Space X[r]
private local instance referencePointCompact (r : ℕ) : CompactSpace K[r] :=
  compactSpace_quaternionicCompactRealPoints r
private local instance referenceProductMeasurable (r t : ℕ) : MeasurableSpace (K[r] × K[t]) :=
  borel _
private local instance referenceProductBorel (r t : ℕ) : BorelSpace (K[r] × K[t]) := ⟨rfl⟩

local notation "K₀" => K[s + m] × K[s]
local notation "κ" => productPointHom R[s + m] R[s]
  (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s])
local notation:max "ρ" «μ»:max x:max => (pointRepresentation (S «μ» x).coaction).comp κ
local notation:max "ev" «μ»:max x:max => (N).parameterEvaluation (P).preservesBracket (χ «μ» x) (Z «μ»)

/-- For the actual transported action and any positive invariant reference
form, the original detecting neighbour has a nonzero matrix coefficient
against the lowest isotypic space in an original real Lie direction.
The covariance and evaluation identities are precisely those constructed
by `quaternionicResidualOrdinaryStandard_exists_symmetricCompactFamily`. -/
theorem quaternionicResidualOrdinaryStandard_exists_real_detecting_coefficient
    («μ» : Weight s) (hμ : Antitone «μ»)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) «μ»))
    (F : QuaternionicDeformationParameters s m «μ»)
    (π : ℝ → g →ₗ⁅ℂ⁆ Module.End ℂ (S «μ» (F.exponentsAt 0)).V)
    (hcov : ∀ v (k : K₀) X u, ρ «μ» (F.exponentsAt 0) k (π v X u) =
      π v (atPoint (κ k).ofConv (P).pairCoordinates.adjoint X)
        (ρ «μ» (F.exponentsAt 0) k u))
    (hEval : ∀ (X : g) u, ev «μ» (F.exponentsAt 0) (π 1 X u - π 0 X u) =
      quaternionicMovingBlockTrace m F.moving X • ev «μ» (F.exponentsAt 0) u)
    (B : (S «μ» (F.exponentsAt 0)).V →ₗ⋆[ℂ] (S «μ» (F.exponentsAt 0)).V →ₗ[ℂ] ℂ)
    (hsB : B.IsSymm) (hpB : ∀ u ≠ 0, 0 < (B u u).re)
    (hKB : ∀ k : K₀, ∀ u w,
      B (ρ «μ» (F.exponentsAt 0) k u) (ρ «μ» (F.exponentsAt 0) k w) = B u w) :
    letI := (S «μ» (F.exponentsAt 0)).coaction
    ∀ (j : TauCeti.Comodule.Hom ℂ A U (S «μ» (F.exponentsAt 0)).V), j ≠ 0 →
      ∃ σ : Fin s ⊕ Fin s,
        (Antitone (minusculeShift «μ» σ) ∧ ∀ i, 0 ≤ minusculeShift «μ» σ i) ∧
        (if ∃ i ∈ F.moving, «μ» i = 1 then
          ∃ R, σ = .inr R ∧ «μ» R = 1 ∧ ∀ i, R < i → «μ» i ≠ 1
         else ∃ R, σ = .inl R ∧ «μ» R = 0 ∧ ∀ i, i < R → «μ» i ≠ 0) ∧
        ∃ θ : CompactType A₀,
          (D).IsHighestWeight θ
            (originalQuaternionicCompactWeightEquiv (s + m) s
              (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
                minusculeRowWeight (fun i ↦ («μ» i : ℂ)) + minusculeSignedWeight σ)) ∧
          (D).IsNeighbor δ θ ∧
          ∃ (Y : g₀)
            (u : isotypic ((pointRepresentation δ.action).comp κ) (ρ «μ» (F.exponentsAt 0)))
            (w : isotypic ((pointRepresentation θ.action).comp κ) (ρ «μ» (F.exponentsAt 0))),
            B w (π 1 ((1 : ℂ) ⊗ₜ[ℝ] Y) u - π 0 ((1 : ℂ) ⊗ₜ[ℝ] Y) u) ≠ 0 := by
  classical
  letI := (S «μ» (F.exponentsAt 0)).coaction
  intro j hj
  have detected := quaternionicResidualOrdinaryMovingAction_exists_detecting_neighbor
    n m δ «μ» hμ hδ F π hEval j hj
  refine detected.elim fun σ hσ ↦ ?_
  refine hσ.2.2.elim fun θ hθ ↦ ?_
  letI := θ.action
  refine hθ.2.2.elim fun H hne ↦ ?_
  refine ⟨σ, hσ.1, hσ.2.1, θ, hθ.1, hθ.2.1, ?_⟩
  have hκ := (quaternionicCompactPair_real_points (s + m) s).1
  have hκcont : ∀ a : A, Continuous fun k : K₀ ↦ (κ k).ofConv a :=
    continuous_productPointHom R[s + m] R[s] _ _
      (CompactRealPoints.continuous_evaluation R[s + m])
      (CompactRealPoints.continuous_evaluation R[s])
  let μK : Representation ℂ K₀ U := (pointRepresentation δ.action).comp κ
  let τ : Representation ℂ K₀ (Fin θ.dim → ℂ) := (pointRepresentation θ.action).comp κ
  let α : Representation ℂ K₀ g := (pointRepresentation (P).pairCoordinates.adjoint).comp κ
  let β : Representation ℂ K₀ (P).p := (pointRepresentation
    ((P).noncompactAdjointComodule (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s))).comp κ
  let : IsIrreducible τ := restriction_irreducible κ hκ θ.action θ.simple
  let : IsSemisimpleRepresentation (ρ «μ» (F.exponentsAt 0)) :=
    restriction_semisimple κ hκ
      (CompactHecke.isLinearlyReductive_of_compactPoints κ hκcont hκ)
      (S «μ» (F.exponentsAt 0)).coaction
  let jK : μK.IntertwiningMap (ρ «μ» (F.exponentsAt 0)) :=
    ⟨j.toLinearMap, fun k ↦ LinearMap.ext fun u ↦
      (atPoint_natural (κ k).ofConv j.toLinearMap j.map_coact u).symm⟩
  let Δ := (π 1).toLinearMap - (π 0).toLinearMap
  have hΔ (k : K₀) (X : g) (u : (S «μ» (F.exponentsAt 0)).V) :
      ρ «μ» (F.exponentsAt 0) k (Δ X u) = Δ (α k X) (ρ «μ» (F.exponentsAt 0) k u) := by
    exact (map_sub (ρ «μ» (F.exponentsAt 0) k) (π 1 X u) (π 0 X u)).trans
      (congrArg₂ (· - ·) (hcov 1 k X u) (hcov 0 k X u))
  have hTensor (k : K₀) (z : U ⊗[ℂ] (P).p) :
      atPoint (κ k).ofConv (originalTensorComodule n m δ) z = (μK.tprod β) k z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul u X =>
      exact atPoint_tensor (κ k).ofConv δ.action
        ((P).noncompactAdjointComodule (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)) u X
  let HK : τ.IntertwiningMap (μK.tprod β) :=
    ⟨H.toLinearMap, fun k ↦ LinearMap.ext fun t ↦
      (atPoint_natural (κ k).ofConv H.toLinearMap H.map_coact t).symm.trans (hTensor k (H t))⟩
  let i : β.IntertwiningMap α :=
    ⟨(P).p.subtype, fun k ↦ LinearMap.ext fun X ↦
      (atPoint_natural (κ k).ofConv (P).p.subtype
        ((P).noncompactAdjointComodule_inclusion
          (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)) X).symm⟩
  have hex := exists_positive_invariant_form_of_compactPoints κ hκcont θ.action
  refine hex.elim fun b hb ↦ ?_
  exact real_detecting_of_tensor_component τ α μK β (ρ «μ» (F.exponentsAt 0)) jK
    Δ hΔ HK i hne b hb.1 hb.2.2 hb.2.1 B hsB hpB hKB

end OriginalCompactReference
end ClassicalFPP.SectionFive
