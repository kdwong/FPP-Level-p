import ClassicalFPP.SectionFourTrivialPlaneNativeReflectionMatrix
import ClassicalFPP.SectionFourTrivialPrescribedWallCommonEvaluation
import ClassicalFPP.SectionFourTrivialPlaneFineSpectator
import ClassicalFPP.SectionFourTrivialPlaneCartanReflection
import ClassicalFPP.SectionFourTrivialPlaneCartanTransfer
import ClassicalFPP.SectionFourTrivialPlaneLowestNormalization
import ClassicalFPP.SectionFourTrivialAllPointMorphisms
import ClassicalFPP.SectionFourTrivialPrescribedWallPointLift
import ClassicalFPP.SectionFourTrivialPrescribedWallEvaluationCovariance
import ClassicalFPP.SectionFourTrivialPrescribedPlaneEvaluations
import ClassicalFPP.SectionFourTrivialPrescribedWallBlocks
import ClassicalFPP.SectionFourTrivialWallCompactPoints
import ClassicalFPP.SectionFourTrivialPlanePointCovariance
import ClassicalFPP.SectionFourTrivialPlaneTensorTransition
import ClassicalFPP.SectionFourTrivialPlaneDifferentiatedContraction
import ClassicalFPP.SectionFourTrivialCompactTensorContraction
import ClassicalFPP.SectionFourTrivialPlaneOrthogonalRaised
import ClassicalFPP.SectionFourTrivialWallCompactTangent
import ClassicalFPP.SectionFourTrivialPlaneFrobeniusCoordinates
import ClassicalFPP.SectionFourTrivialPrescribedPlaneFinePoints
import ClassicalFPP.SectionFourLemma47CompactPointProductEquiv

noncomputable section

set_option quotPrecheck false

open CategoryTheory LieAlgebra LieModule Matrix Representation WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionFour

open RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m R j b : ℕ}
local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "WallCoordinate" grade => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate grade
local notation "signedWeight" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ax" => Fin r ⊕ Fin r

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

set_option hygiene false

local notation "fineSplit" => lemma47SplitAxis I e d
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)

local notation "wallSplit" => s.descendingWall i
local notation:max "ρ" c:arg => pointRepresentation c
local notation:max "V" Z:arg side:arg =>
  prescribedWallRelativeStandardModule (n := r) e d hd he S s href Z i side t v
local notation:max "ev" Z:arg side:arg =>
  prescribedWallRelativeEvaluation (n := r) e d hd he S s href Z i side t v

local notation "planeFrame" => prescribedPlaneLineFrame e p q
local notation "ε" => prescribedPlaneLineSign e p sgn
local notation "planeAxis" k => exchangeSignedAxes ε (Sum.inl (planeFrame (Sum.inl k)))
local notation "Jp" => (Sum.inl p : J)
local notation "Jq" => (Sum.inr (Sum.inr q) : J)
local notation "hpq" => (Sum.inl_ne_inr : Jp ≠ Jq)
local notation "blockMap" => ComplementaryRootSignature.exchangeBlockMap Jp Jq hpq
local notation "lab" => (blockMap ∘ lemma47ProductBlockLabel (n := n) e)
local notation "act" => some (⟨Jp,hpq⟩ : {z : J // z ≠ Jq})
local notation "K" => WithConv ((WallCoordinate wallSplit) →ₐ[ℂ] ℂ)

local notation "K₀" => WithConv ((WallCoordinate fineSplit) →ₐ[ℂ] ℂ)
local notation "O" => planeOrthogonalMatrixGroup
local notation "A₃" => compactSymplecticCoordinateAlgebra 3
local notation "P₃" => lemma47NativePointOfMatrixHom 3
local notation "O₂" => WithConv (planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
local notation "σ₀" =>
  (show K₀ →* K from BialgHom.mapDomain (prescribedWallOriginalCompactRestriction e d hd he S s href Z i false))
local notation "π" => pointRepresentation («B» := WallCoordinate wallSplit) (V Z false).coaction
local notation "π'" => pointRepresentation («B» := WallCoordinate wallSplit) (V Z true).coaction
local notation:max "j₀" hc:arg => (lemma47PlaneLineWallLie planeFrame ε wallSplit hc)
local notation "G₀" => Matrix.GeneralLinearGroup (Fin 3) ℂ
local notation "Hₛ" => ∀ a : {a : Option {j : J // j ≠ Jq} // a ≠ act},
  Matrix.GeneralLinearGroup {j : Fin r // lab j = a.val} ℂ

local notation "S₃" k => Sym[ℂ]^k (Fin 3 → ℂ)
local notation "baseCoaction" k => symmetricPowerComodule (centralNativeCompactDefining 3)
  (compactCoordinateAlgebraicPointsSeparate 3) k
local notation "baseAction" k => (originalCompactMatrixAction 3 (baseCoaction k)).comp compactLie.incl

set_option hygiene true

set_option allowUnsafeReducibility true in
attribute [local irreducible] prescribedWallRelativeStandardModule prescribedWallRelativeEvaluation
  prescribedWallOriginalCompactRestriction

private local instance planeComparisonSourceRing (k : ℕ) :
    LieRingModule compactLie (S₃ k) :=
  LieRingModule.compLieHom _ (baseAction k)

private local instance planeComparisonSourceLie (k : ℕ) :
    LieModule ℂ compactLie (S₃ k) :=
  LieModule.compLieHom _ (baseAction k)

private theorem plane_involutive_smul {E : Type} [AddCommGroup E] [Module ℂ E]
    {c : ℂ} (hc : c ^ 2 = 1) (z : E) : c • (c • z) = z := by
  rw [smul_smul, ← pow_two, hc, one_smul]

set_option maxHeartbeats 9500000 in
/-- The reflection and the common spectator action identify the two
relative Frobenius spaces that enter the raised comparison. -/
theorem prescribedPlaneLineWall_raised_after_fine_comparison
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (S : Finset (Fin b))
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u w : Fin (n + 1) ⊕ Fin (n + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) w →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) w)
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card) (t : J → ℂ) (v : ℂ)
    (p : Fin R) (q : Fin b) (sgn : Bool)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))
    (hc : ∀ j l : Fin 3, signedWeight wallSplit (planeAxis j) = signedWeight wallSplit (planeAxis l))
    (G : K →* O) (hG : ∀ g, (G g).val.val = planeWallActiveMatrix planeFrame wallSplit ε g)
    {W₀ : Type} [AddCommGroup W₀] [Module ℂ W₀] (ω : Representation ℂ K W₀)
    (jNew : K →* matrixBlockPoints lab)
    (hjNew : ∀ z, matrixBlockPointsEmbedding lab (jNew z) =
      (originalNativeSymplecticMatrixCoordinates r).points (wallSignCompactPoint ε) *
        lemma47SignedWallNativePoint wallSplit z *
        ((originalNativeSymplecticMatrixCoordinates r).points (wallSignCompactPoint ε))⁻¹)
    (ω₀ : Representation ℂ Hₛ W₀)
    (hω : ω = ω₀.comp ((MonoidHom.snd _ _).comp ((matrixBlockPoints_activeEquiv lab act).toMonoidHom.comp jNew)))
    (k : ℕ) (hk : 2 ≤ k)
    [LieRingModule planeLie Z.V] [LieModule ℂ planeLie Z.V]
    (hs : PlaneFibreSmallWeights (D := Z.V) k)
    (eigenvalue : ℂ) (hEigenSquare : eigenvalue^2 = 1)
    (cU : RationalRepresentation A₃ (S₃ k)) :
    ∀ (U : LieSubmodule ℂ compactLie (S₃ k))
    [LieModule.IsIrreducible ℂ compactLie U]
    (hU : ∀ g : O, ∀ z ∈ U, atPoint (P₃ g.val).ofConv cU z ∈ U)
    (hCU : ∀ X : compactLie, originalCompactMatrixAction 3 cU X.val =
      originalCompactMatrixAction 3 (baseCoaction k) X.val)
    (hCUEigen : ∀ z, atPoint (P₃ (-(1 : G₀))).ofConv cU z = eigenvalue • z)
    (u : U) (Pu : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)))
    {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (c : RationalRepresentation A₃ M),
    let ringRaised : LieRingModule compactLie M := LieRingModule.compLieHom M
      ((originalCompactMatrixAction 3 c).comp compactLie.incl)
    let lieRaised : LieModule ℂ compactLie M := LieModule.compLieHom M
      ((originalCompactMatrixAction 3 c).comp compactLie.incl)
    ∀ (P : LieSubmodule ℂ compactLie M)
    [LieModule.IsIrreducible ℂ compactLie P]
    (hP : ∀ g : O, ∀ z ∈ P, atPoint (P₃ g.val).ofConv c z ∈ P)
    (hPEigen : ∀ z : M, atPoint (P₃ (-(1 : G₀))).ofConv c z = eigenvalue • z)
    (uP : P) (PuP : compact_sl2.HasPrimitiveVectorWith uP (2 * (((k+1 : ℕ) : ℂ))))
    (τ₁ : Representation ℂ O (targetSubmodule (k : ℂ) u))
    (hτ₁ : ∀ (g : O) (z : targetSubmodule (k : ℂ) u), (τ₁ g z).val =
      (planeOrthogonalSymmetric.tprod (planeNativeOrthogonalType cU U.toSubmodule hU)) g z.val)
    (E : τ₁.Equiv (planeNativeOrthogonalType c P.toSubmodule hP)),
    let ringSubmodule : LieRingModule compactLie P.toSubmodule :=
      inferInstanceAs (LieRingModule compactLie P)
    ∀ (hEL : ∀ (X : compactLie) (z : targetSubmodule (k : ℂ) u),
      (E ⁅X,z⁆ : P) = ⁅X,(E z : P)⁆),
    let τ : Representation ℂ K U := (planeNativeOrthogonalType cU U.toSubmodule hU).comp G
    let τ' : Representation ℂ K (targetSubmodule (k : ℂ) u) := τ₁.comp G
    ∀ (c₀ : TauCeti.Comodule ℂ (WallCoordinate wallSplit) (U ⊗[ℂ] W₀)), ρ c₀ = τ.tprod ω →
    ∀ (cα : TauCeti.Comodule ℂ (WallCoordinate wallSplit) symmetricTracefree),
      ρ cα = planeOrthogonalSymmetric.comp G →
    (∀ (z : ℂˣ) (j : ℤ) (u : Z.V), ⁅planeH,u⁆ = (j : ℂ) • u →
      atPoint (lemma47PlaneDiagonalProbe e d hd he p z) Z.coaction u = ((z ^ j : ℂˣ) : ℂ) • u) →
    (∀ (g : K₀) (z : Z.V), ⁅planeH,(ρ Z.coaction) g z⁆ =
      (planeOrthogonalGenericMatrix.map ((prescribedPlaneFineProjection e d hd he p) g).ofConv).det •
        (ρ Z.coaction) g ⁅planeH,z⁆) →
    ∀ T : (π).IntertwiningMap π',
    let Γ := (V Z false).action.comp (j₀ hc)
    let Γ' := (V Z true).action.comp (j₀ hc)
    (∀ (Y : Mat) (z : (V Z false).V), T (Γ Y z) = Γ' Y (T z)) →
    (∀ z z' : (V Z false).V, (∀ g : K, ev Z false (π g z) = ev Z false (π g z')) → z = z') →
    (∀ (g : K) (Y : symmetricTracefree) (z : (V Z false).V),
      π g (Γ Y.val z) = Γ ((ρ cα) g Y).val (π g z)) →
    ∀ x₀ t₀ : ℂ,
    (∀ (Y : planeParabolic) (z : (V Z false).V), ev Z false (Γ Y.val z) =
      normalizedPlaneInducingAction (planeUntwistedAction (D := Z.V)) x₀ t₀ Y (ev Z false z)) →
    (∀ (Y : oppositePlaneParabolic) (z : (V Z true).V), ev Z true (Γ' Y.val z) =
      normalizedOppositePlaneInducingAction (planeUntwistedAction (D := Z.V)) x₀ t₀ Y (ev Z true z)) →
    (∀ (side : Bool) (L : (τ.tprod ω).IntertwiningMap (ρ (V Z side).coaction))
      (X : compactLie) (z : U) (w : W₀),
      (V Z side).action (j₀ hc X.val) (L (z ⊗ₜ[ℂ] w)) = L (⁅X,z⁆ ⊗ₜ[ℂ] w)) →
    (∀ (L : (τ'.tprod ω).IntertwiningMap π) (X : compactLie)
      (z : targetSubmodule (k : ℂ) u) (w : W₀),
      Γ X.val (L (z ⊗ₜ[ℂ] w)) = L (⁅X,z⁆ ⊗ₜ[ℂ] w)) →
    (∀ (L : (τ.tprod ω).IntertwiningMap π),
      (ev Z true).comp (T.comp L).toLinearMap = (ev Z false).comp L.toLinearMap) →
    x₀ - t₀ - ((k : ℂ) + 1) / 2 ≠ 0 →
    Function.Injective (IntertwiningMap.llcomp (τ'.tprod ω) π π' T) := by
  classical
  intro U _ hU hCU hCUEigen u Pu M _ _ _ c
  intro ringRaised lieRaised P _ hP hPEigen uP PuP τ₁ hτ₁ E
  let action := (originalCompactMatrixAction 3 c).comp compactLie.incl
  intro ringSubmodule hEL τ τ' c₀ hc₀ cα hα hcircle hZadj T Γ Γ'
    hT hsep hΓ x₀ t₀ hP₀ hP₁ hK hK' hNorm hnum
  let V' := targetSubmodule (k : ℂ) u
  let α := ρ cα
  have hαRep : α = planeOrthogonalSymmetric.comp G := hα
  let r₀ := prescribedWallOriginalCompactRestriction e d hd he S s href Z i false
  let sectionPoint := prescribedPlaneFineSection e d hd he p
  let projection := prescribedPlaneFineProjection e d hd he p
  let factors : K₀ →* Lemma47CompactFactorPoints R j b m :=
    (lemma47SplitCompactPointProductEquiv e d hd he).toMonoidHom
  let χ : K₀ →* rootsOfUnity 2 ℂ :=
    (Pi.evalMonoidHom (fun _ : Fin j ⊕ Fin b ↦ rootsOfUnity 2 ℂ) (.inr q)).comp
      ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp factors))
  letI : Group K₀ := AlgHom.convGroup
  letI : Group O₂ := AlgHom.convGroup
  let F := projection.ker
  let R₀ := sectionPoint (toConv planeOrthogonalReflectionPoint)
  let C₀ (z : ℂˣ) := sectionPoint (toConv (planeOrthogonalDiagonalPoint z))
  have hGfine (g : K₀) : (G (σ₀ g)).val.val = planeNativeFineMatrix (projection g) (χ g).val.val := by
    rw [hG]
    exact prescribedPlaneFineActiveMatrix e d hd he p q wallSplit sgn r₀
      (prescribedWallOriginalCompactRestriction_ambient e d hd he S s href Z i false) g
  have hGsect (g : O₂) : (G (σ₀ (sectionPoint g))).val.val = planeNativeFineMatrix g 1 := by
    rw [hGfine,prescribedPlaneFineProjection_section]
    change planeNativeFineMatrix _ ((lemma47SplitCompactPointProductEquiv e d hd he
      ((lemma47SplitCompactPointProductEquiv e d hd he).symm (Pi.mulSingle p g,1))).2.1 (.inr q)).val.val = _
    simp
  have hωsect (g : O₂) (w : W₀) : ω (σ₀ (sectionPoint g)) w = w := by
    let spectator : K →* Hₛ :=
      (MonoidHom.snd _ _).comp ((matrixBlockPoints_activeEquiv lab act).toMonoidHom.comp jNew)
    have hx : spectator (σ₀ (sectionPoint g)) = 1 :=
      prescribedPlaneFineSection_spectator_eq_one e d hd he p q sgn wallSplit r₀
        (prescribedWallOriginalCompactRestriction_ambient e d hd he S s href Z i false) jNew hjNew g
    have hω' : ω = ω₀.comp spectator := hω
    rw [hω', MonoidHom.comp_apply, hx, map_one, Module.End.one_apply]
  let ρ₀ := ρ Z.coaction
  have hEvalEquiv := prescribedWallRelativeEvaluation_equivariant
    (n := r) (m := m) (R := R) (j := j) (b := b) e d hd he S s href Z i false t v
  let R := σ₀ R₀
  have hR₂ : R₀ * R₀ = 1 := by
    rw [← map_mul sectionPoint,planeComplexReflection_square,map_one]
  have hRWall : R * R = 1 := by
    change (BialgHom.mapDomain r₀) R₀ * (BialgHom.mapDomain r₀) R₀ = 1
    rw [← map_mul, hR₂, map_one]
  let RU := planePointLinearEquiv τ R hRWall
  let RV := planePointLinearEquiv (U := V') τ' R hRWall
  let RD := planePointLinearEquiv ρ₀ R₀ hR₂
  let RS := planePointLinearEquiv α R hRWall
  have hRU₂ (u : U) : RU (RU u) = u := by
    change τ (σ₀ R₀) (τ (σ₀ R₀) u) = u
    rw [← Module.End.mul_apply,← map_mul,← map_mul,hR₂,map_one,map_one]
    rfl
  have hRD₂ (d : Z.V) : RD (RD d) = d := by
    change ρ₀ R₀ (ρ₀ R₀ d) = d
    rw [← Module.End.mul_apply,← map_mul,hR₂,map_one]
    rfl
  have hRD (d : Z.V) : RD ⁅planeH,d⁆ = -⁅planeH,RD d⁆ := by
    have hh := hZadj R₀ d
    change ⁅planeH,RD d⁆ = _ at hh
    rw [prescribedPlaneFineProjection_section,planeOrthogonalReflectionPoint_matrix] at hh
    change (ρ Z.coaction) R₀ ⁅planeH,d⁆ = _
    simpa [planeOrthogonalIsotropicForm,Matrix.det_fin_two] using (congrArg Neg.neg hh).symm
  have hRmat : (G R).val.val = Matrix.diagonal ![1,(-1 : ℂ),1] :=
    (hGsect (toConv planeOrthogonalReflectionPoint)).trans planeNativeFineMatrix_reflection
  have hRC : (G R).val.val * cartanH.val * ((G R).val⁻¹).val = -cartanH.val := by
    have hInv : (G R).val⁻¹ = (G R).val := by
      apply inv_eq_of_mul_eq_one_right
      change ((G R * G R : O)).val = (1 : O).val
      rw [← map_mul, hRWall, map_one]
    rw [hInv, hRmat]
    exact planeNativeReflection_conj_cartanH
  have hRU (z : U) : RU ⁅cartanH,z⁆ = -⁅cartanH,RU z⁆ :=
    planeNativeOrthogonalType_antiCartan cU (baseAction k) (hCU cartanH).symm U hU (G R) hRC z
  have hRVH (z : V') : RV ⁅cartanH,z⁆ = -⁅cartanH,RV z⁆ := by
    let refl : Module.End ℂ (↥P) := planeNativeOrthogonalType c P.toSubmodule hP (G R)
    have hE (u : V') : E (RV u) = refl (E u) :=
      E.toIntertwiningMap.isIntertwining _ _ (G R) u
    have hRefl (a : P) : refl ⁅cartanH,a⁆ = -⁅cartanH,refl a⁆ :=
      planeNativeOrthogonalType_antiCartan c action rfl P hP (G R) hRC a
    exact planeCartan_anti_of_equiv (U := V') (W := ↥P)
      E.toLinearEquiv RV refl hE (hEL cartanH) hRefl z
  have hRS (Y : symmetricTracefree) : activeCoordinate (RS Y) = activeCoordinate Y := by
    change activeCoordinate (α R Y) = activeCoordinate Y
    rw [hαRep]
    change ((G R).val.val * Y.val * (G R).val.val.transpose) 2 2 = Y.val 2 2
    rw [hRmat,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]
    simp
  have hRV (z : V') : (RV z).val = TensorProduct.map RS.toLinearMap RU.toLinearMap z.val := by
    change (τ' R z).val = (α.tprod τ) R z.val
    rw [hαRep]
    exact hτ₁ (G R) z
  have hEval (f : (τ'.tprod ω).IntertwiningMap π) w :
      let ψ := (TensorProduct.curry ((ev Z false).comp f.toLinearMap)).flip w
      IsPlaneCartanEvaluation ψ ∧ IsPlaneReflectionEvaluation RV RD ψ := by
    intro ψ
    constructor
    · intro z
      change ev Z false (f (⁅cartanH,z⁆ ⊗ₜ[ℂ] w)) =
        (2 : ℂ) • ⁅planeH,ev Z false (f (z ⊗ₜ[ℂ] w))⁆
      have h := hP₀ planeCartanParabolic (f (z ⊗ₜ[ℂ] w))
      rw [normalizedPlaneInducingAction_cartan] at h
      exact (congrArg (ev Z false) (hK' f cartanH z w)).symm.trans h
    · intro u
      have h := f.isIntertwining _ _ R (u ⊗ₜ[ℂ] w)
      change f (RV u ⊗ₜ[ℂ] ω R w) = π R (f (u ⊗ₜ[ℂ] w)) at h
      have hωR : ω R w = w := hωsect (toConv planeOrthogonalReflectionPoint) w
      have h' := (congrArg (fun a : W₀ ↦ f (RV u ⊗ₜ[ℂ] a)) hωR.symm).trans h
      exact (congrArg (ev Z false) h').trans (hEvalEquiv R₀.ofConv _)
  have hτC (z : ℂˣ) (j : ℤ) (u : U) (hu : ⁅cartanH,u⁆ = (2 * (j : ℂ)) • u) :
      τ (σ₀ (C₀ z)) u = ((z ^ j : ℂˣ) : ℂ) • u := by
    apply Subtype.ext
    apply planeNativeFineCircle_at_eigen cU z _ (hGsect _) j u
    rw [hCU]
    exact congrArg Subtype.val hu
  have hProjection (g : F) : projection g.val = 1 := g.property
  have hGminus (g : F) (hχ : (χ g.val).val.val = -1) :
      (G (σ₀ g.val)).val = -(G (σ₀ (C₀ (-1)))).val := by
    apply Units.ext
    change (G (σ₀ g.val)).val.val = -(G (σ₀ (C₀ (-1)))).val.val
    calc
      _ = planeNativeFineMatrix 1 (-1) := by rw [hGfine,hProjection g,hχ]
      _ = -planeNativeFineMatrix (toConv (planeOrthogonalDiagonalPoint (-1))) 1 :=
        planeNativeFineMatrix_lineSign_minus
      _ = _ := congrArg Neg.neg (hGsect (toConv (planeOrthogonalDiagonalPoint (-1)))).symm
  have hτM (g : F) (hχ : (χ g.val).val.val = -1) (j : ℤ) (u : U)
      (hu : ⁅cartanH,u⁆ = (2 * (j : ℂ)) • u) :
      τ (σ₀ g.val) u = (eigenvalue * (((-1 : ℂˣ) ^ j : ℂˣ) : ℂ)) • u := by
    apply Subtype.ext
    let sMinus := (G (σ₀ (C₀ (-1)))).val
    have hv : atPoint (P₃ sMinus).ofConv cU (u : S₃ k) =
        (((-1 : ℂˣ) ^ j : ℂˣ) : ℂ) • (u : S₃ k) := congrArg Subtype.val (hτC (-1) j u hu)
    calc
      _ = atPoint (P₃ (-sMinus)).ofConv cU (u : S₃ k) :=
        congrArg (fun a : G₀ ↦ atPoint (P₃ a).ofConv cU (u : S₃ k)) (hGminus g hχ)
      _ = eigenvalue • atPoint (P₃ sMinus).ofConv cU (u : S₃ k) :=
        planeNativePoint_neg_apply cU eigenvalue hCUEigen sMinus (u : S₃ k)
      _ = eigenvalue • ((((-1 : ℂˣ) ^ j : ℂˣ) : ℂ) • (u : S₃ k)) := congrArg (eigenvalue • ·) hv
      _ = _ := smul_smul _ _ _
  have hτ'M (g : F) (hχ : (χ g.val).val.val = -1) (j : ℤ) (z : V')
      (hz : ⁅cartanH,z⁆ = (2 * (j : ℂ)) • z) :
      τ' (σ₀ g.val) z = (eigenvalue * (((-1 : ℂˣ) ^ j : ℂˣ) : ℂ)) • z := by
    apply E.injective
    apply Subtype.ext
    have hE := E.toIntertwiningMap.isIntertwining _ _ (G (σ₀ g.val)) z
    change E (τ' (σ₀ g.val) z) = _ at hE
    let sMinus := (G (σ₀ (C₀ (-1)))).val
    have hEz : ⁅cartanH,E z⁆ = (2 * (j : ℂ)) • E z :=
      (hEL cartanH z).symm.trans ((congrArg E hz).trans (map_smul E.toLinearEquiv _ _))
    have hv : atPoint (P₃ sMinus).ofConv c ((E z : P) : M) =
        (((-1 : ℂˣ) ^ j : ℂˣ) : ℂ) • ((E z : P) : M) :=
      planeNativeFineCircle_at_eigen c (-1) sMinus (hGsect (toConv (planeOrthogonalDiagonalPoint (-1))))
        j ((E z : P) : M) (congrArg Subtype.val hEz)
    calc
      _ = atPoint (P₃ (G (σ₀ g.val)).val).ofConv c ((E z : P) : M) := congrArg Subtype.val hE
      _ = atPoint (P₃ (-sMinus)).ofConv c ((E z : P) : M) :=
        congrArg (fun a : G₀ ↦ atPoint (P₃ a).ofConv c ((E z : P) : M)) (hGminus g hχ)
      _ = eigenvalue • atPoint (P₃ sMinus).ofConv c ((E z : P) : M) :=
        planeNativePoint_neg_apply c eigenvalue hPEigen sMinus ((E z : P) : M)
      _ = eigenvalue • ((((-1 : ℂˣ) ^ j : ℂˣ) : ℂ) • ((E z : P) : M)) := congrArg (eigenvalue • ·) hv
      _ = (eigenvalue * (((-1 : ℂˣ) ^ j : ℂˣ) : ℂ)) • ((E z : P) : M) := smul_smul _ _ _
      _ = _ := (congrArg Subtype.val (map_smul E.toLinearEquiv _ z)).symm
  let μ := eigenvalue * (-1 : ℂ) ^ k
  have hμ : μ ^ 2 = 1 := by
    rw [mul_pow,hEigenSquare,one_mul,← pow_mul,mul_comm,pow_mul]
    norm_num
  let csign : F →* ℂ := rootsOfUnitySignCharacter μ hμ (χ.comp F.subtype)
  let η : Representation ℂ F Z.V := planeScalarTwist csign (ρ₀.comp F.subtype)
  have hη₀ (g : F) (z : Z.V) :
      η g z = (if (χ g.val).val.val = 1 then (1 : ℂ) else μ) • ρ₀ g.val z :=
    rfl
  have hηH (g : F) (u : Z.V) : η g ⁅planeH,u⁆ = ⁅planeH,η g u⁆ := by
    have hcomm : ⁅planeH,ρ₀ g.val u⁆ = ρ₀ g.val ⁅planeH,u⁆ := by
      have h := hZadj g.val u
      change ⁅planeH,ρ₀ g.val u⁆ =
        (planeOrthogonalGenericMatrix.map (projection g.val).ofConv).det •
          ρ₀ g.val ⁅planeH,u⁆ at h
      have hd : (planeOrthogonalGenericMatrix.map (projection g.val).ofConv).det = 1 := by
        rw [hProjection g, planeOrthogonalPoint_one_matrix, Matrix.det_one]
      exact h.trans ((congrArg (fun c : ℂ ↦ c • ρ₀ g.val ⁅planeH,u⁆) hd).trans (one_smul _ _))
    let a : ℂ := if (χ g.val).val.val = 1 then 1 else μ
    calc
      η g ⁅planeH,u⁆ = a • ρ₀ g.val ⁅planeH,u⁆ := hη₀ g _
      _ = a • ⁅planeH,ρ₀ g.val u⁆ := congrArg (a • ·) hcomm.symm
      _ = ⁅planeH,a • ρ₀ g.val u⁆ := (lie_smul _ _ _).symm
      _ = ⁅planeH,η g u⁆ := congrArg (fun z : Z.V ↦ ⁅planeH,z⁆) (hη₀ g u).symm
  have hηR (g : F) (u : Z.V) : η g (RD u) = RD (η g u) := by
    rw [hη₀,hη₀,map_smul]
    congr 1
    change ρ₀ g.val (ρ₀ R₀ u) = ρ₀ R₀ (ρ₀ g.val u)
    have hcomm : Commute R₀ g.val :=
      prescribedPlaneFineSection_comm e d hd he p (toConv planeOrthogonalReflectionPoint) g
    have h := congrArg (fun a : K₀ ↦ ρ₀ a u) hcomm.eq.symm
    simpa only [map_mul, Module.End.mul_apply] using h
  have hLine (g : F) : (χ g.val).val.val = 1 ∨ (χ g.val).val.val = -1 := by
    have h := (mem_rootsOfUnity' 2 (χ g.val).val).mp (χ g.val).property
    exact sq_eq_one_iff.mp h
  have hτ1 (g : F) (h : (χ g.val).val.val = 1) : G (σ₀ g.val) = 1 := by
    apply Subtype.ext
    apply Units.ext
    change (G (σ₀ g.val)).val.val = 1
    rw [hGfine, hProjection g, h]
    exact planeNativeFineMatrix_one
  let raisedEquiv : V' ≃ₗ[ℂ] ↥P := E.toLinearEquiv
  let uRaised : V' := raisedEquiv.symm uP
  have hPrimitive : compact_sl2.HasPrimitiveVectorWith uRaised (2 * (((k + 1 : ℕ) : ℂ))) := by
    change compact_sl2.HasPrimitiveVectorWith (raisedEquiv.symm uP) (2 * (((k + 1 : ℕ) : ℂ)))
    exact plane_primitive_of_equiv (L := compactLie) (U := V') (H := ↥P)
      compact_sl2 raisedEquiv (fun X z ↦ hEL X z) uP PuP
  letI : FiniteDimensional ℂ (S₃ k) :=
    Module.Finite.of_surjective (SymmetricPower.mk ℂ (Fin k) (Fin 3 → ℂ))
      (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin k) (Fin 3 → ℂ)))
  letI : FiniteDimensional ℂ U := inferInstanceAs (FiniteDimensional ℂ U.toSubmodule)
  letI : FiniteDimensional ℂ (↥P) := inferInstanceAs (FiniteDimensional ℂ P.toSubmodule)
  letI : FiniteDimensional ℂ V' :=
    FiniteDimensional.of_injective raisedEquiv.toLinearMap raisedEquiv.injective
  letI : LieModule.IsIrreducible ℂ compactLie V' :=
    planeTarget_irreducible_of_primitive k (by omega) u Pu
  have hEvalF (f : (τ'.tprod ω).IntertwiningMap π) (g : F) (z : V') (w : W₀) :
      ev Z false (f (z ⊗ₜ[ℂ] ω (σ₀ g.val) w)) = η g (ev Z false (f (z ⊗ₜ[ℂ] w))) := by
    let wallPoint := σ₀ g.val
    let wPoint := ω wallPoint w
    let ψ : V' →ₗ[ℂ] Z.V := (TensorProduct.curry ((ev Z false).comp f.toLinearMap)).flip wPoint
    let value := ev Z false (f (z ⊗ₜ[ℂ] w))
    have hPointEval : ψ (τ' wallPoint z) = ρ₀ g.val value := by
      have hf := f.isIntertwining _ _ wallPoint (z ⊗ₜ[ℂ] w)
      change f (τ' wallPoint z ⊗ₜ[ℂ] wPoint) = π wallPoint (f (z ⊗ₜ[ℂ] w)) at hf
      exact (congrArg (ev Z false) hf).trans (hEvalEquiv g.val.ofConv _)
    change ψ z = η g value
    by_cases hpos : (χ g.val).val.val = 1
    · have hFixed : τ' wallPoint z = z :=
        plane_representation_apply_of_eq_one τ₁ (G wallPoint) (hτ1 g hpos) z
      have hηPos : η g value = ρ₀ g.val value := by
        exact (hη₀ g value).trans ((congrArg (fun t : ℂ ↦ t • ρ₀ g.val value)
            (if_pos hpos)).trans (one_smul _ _))
      exact (congrArg ψ hFixed.symm).trans (hPointEval.trans hηPos.symm)
    · have hneg := (hLine g).resolve_left hpos
      have hηNeg : η g value = μ • ρ₀ g.val value := by
        exact (hη₀ g value).trans (congrArg (fun t : ℂ ↦ t • ρ₀ g.val value) (if_neg hpos))
      have hLineSign :=
        planeFine_lineSign_on_evaluation τ' k (k + 1) le_rfl uRaised hPrimitive
          hs wallPoint eigenvalue (hτ'M g hneg) ψ (hEval f wPoint).1
      have hEvalSign : ψ (τ' wallPoint z) = μ • ψ z :=
        DFunLike.congr_fun hLineSign z
      exact (plane_involutive_smul hμ (ψ z)).symm.trans
        ((congrArg (fun w : Z.V ↦ μ • w) (hEvalSign.symm.trans hPointEval)).trans hηNeg.symm)
  have hFrob (φ : U ⊗[ℂ] W₀ →ₗ[ℂ] Z.V)
      (hφ : ∀ w, IsPlaneCartanEvaluation ((TensorProduct.curry φ).flip w))
      (hφR : ∀ w, IsPlaneReflectionEvaluation RU RD ((TensorProduct.curry φ).flip w))
      (hφF : ∀ g u w, φ (u ⊗ₜ[ℂ] ω (σ₀ g.val) w) = η g (φ (u ⊗ₜ[ℂ] w))) :
      ∃ L : (τ.tprod ω).IntertwiningMap π, (ev Z false).comp L.toLinearMap = φ := by
    have hFfine (g : F) (u' : U) (w : W₀) :
        φ (τ (σ₀ g.val) u' ⊗ₜ[ℂ] ω (σ₀ g.val) w) = ρ₀ g.val (φ (u' ⊗ₜ[ℂ] w)) := by
      let wallPoint := σ₀ g.val
      let wPoint := ω wallPoint w
      let ψ : U →ₗ[ℂ] Z.V := (TensorProduct.curry φ).flip wPoint
      let value := φ (u' ⊗ₜ[ℂ] w)
      have hFvalue : ψ u' = η g value := hφF g u' w
      change ψ (τ wallPoint u') = ρ₀ g.val value
      by_cases hpos : (χ g.val).val.val = 1
      · have hFixed : τ wallPoint u' = u' :=
          plane_representation_apply_of_eq_one (planeNativeOrthogonalType cU U.toSubmodule hU)
            (G wallPoint) (hτ1 g hpos) u'
        have hηPos : η g value = ρ₀ g.val value := by
          exact (hη₀ g value).trans ((congrArg (fun t : ℂ ↦ t • ρ₀ g.val value)
            (if_pos hpos)).trans (one_smul _ _))
        exact (congrArg ψ hFixed).trans (hFvalue.trans hηPos)
      · have hneg := (hLine g).resolve_left hpos
        have hηNeg : η g value = μ • ρ₀ g.val value := by
          exact (hη₀ g value).trans (congrArg (fun t : ℂ ↦ t • ρ₀ g.val value) (if_neg hpos))
        have hLineSign := planeFine_lineSign_on_evaluation τ k k (Nat.le_succ _) u Pu hs
          wallPoint eigenvalue (hτM g hneg) ψ (hφ wPoint)
        have hEvalSign : ψ (τ wallPoint u') = μ • ψ u' :=
          DFunLike.congr_fun hLineSign u'
        exact hEvalSign.trans ((congrArg (fun y : Z.V ↦ μ • y) (hFvalue.trans hηNeg)).trans
          (plane_involutive_smul hμ (ρ₀ g.val value)))
    have hcol (g : K₀) (z : U ⊗[ℂ] W₀) :
        φ ((τ.tprod ω) (σ₀ g) z) = ρ₀ g (φ z) := by
      let C : ℂˣ →* K₀ := sectionPoint.comp planeComplexDiagonalHom
      have hgen (g : K₀) : ∃ a : ℂˣ, ∃ f : F,
          g = C a * f.val ∨ g = C a * R₀ * f.val :=
        prescribedPlaneFineSection_factors e d hd he p g
      have hωC (a : ℂˣ) (w : W₀) : ω (σ₀ (C a)) w = w :=
        hωsect (toConv (planeOrthogonalDiagonalPoint a)) w
      have hωR (w : W₀) : ω (σ₀ R₀) w = w :=
        hωsect (toConv planeOrthogonalReflectionPoint) w
      have hCircle (a : ℂˣ) (j : ℤ) (v : Z.V) (hv : ⁅planeH,v⁆ = (j : ℂ) • v) :
          ρ₀ (C a) v = ((a ^ j : ℂˣ) : ℂ) • v := by
        have hPoint : C a = toConv (lemma47PlaneDiagonalProbe e d hd he p a) :=
          prescribedPlaneFineSection_diagonal e d hd he p a
        exact (congrArg (fun g : K₀ ↦ ρ₀ g v) hPoint).trans (hcircle a j v hv)
      exact planeFine_equivariance_of_generators («K» := K₀) (U := ↥U) (W := W₀) (D := Z.V)
        (τ.comp σ₀) (ω.comp σ₀) ρ₀ k u Pu C R₀ F hgen hωC hωR hτC hCircle
        φ hφ (fun u w ↦ hφR w u) hFfine g z
    set_option backward.isDefEq.respectTransparency false in
      have lift := exists_prescribedWall_relativePointLift (n := n + 1)
        e d hd he S s href Z i false t v («U» := ↥U ⊗[ℂ] W₀) c₀ (τ.tprod ω)
      exact lift hc₀ φ (fun p z ↦ hcol (toConv p) z)
  let ωF : Representation ℂ F W₀ := ω.comp ((σ₀).comp F.subtype)
  have hRaisedType (g : K) (z : V') : (τ' g z).val = (α.tprod τ) g z.val := by
    rw [hαRep]
    exact hτ₁ (G g) z
  have hTransition := @planeWall_raised_tensor_multiplicity_injective K
    (V Z false).V (V Z true).V (↥U) W₀ Z.V AlgHom.convGroup
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    π π' τ ω α Γ Γ' (ev Z false) (ev Z true) T
  have hActions := hTransition hT hsep hΓ x₀ t₀ hP₀ hP₁ (hK false) (hK true) hNorm
  have hReflections := @hActions RU RD RS hRU hRD hRU₂ hRD₂ hRS F inferInstance
  have hLift := hReflections ωF η hηH hηR hFrob
  exact hLift k hk hs u Pu RV hRV hRVH τ' hRaisedType hEval hEvalF hnum

end ClassicalFPP.SectionFour
