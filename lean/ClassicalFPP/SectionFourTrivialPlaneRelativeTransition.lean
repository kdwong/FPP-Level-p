import ClassicalFPP.SectionFourTrivialPlaneRelativeCompactMaps
import ClassicalFPP.SectionFourTrivialPlaneFineComparison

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

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem plane_lowerTensor_compact_action
    {A U V W : Type} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup U] [Module ℂ U] [LieRingModule compactLie U] [LieModule ℂ compactLie U]
    [AddCommGroup V] [Module ℂ V] [LieRingModule compactLie V] [LieModule ℂ compactLie V]
    [AddCommGroup W] [Module ℂ W]
    (sep : AlgebraicPointsSeparate A) (c : TauCeti.Comodule ℂ A symmetricTracefree)
    (d : TauCeti.Comodule ℂ A (V ⊗[ℂ] W)) (e : TauCeti.Comodule ℂ A (U ⊗[ℂ] W))
    (τ : Representation ℂ (WithConv (A →ₐ[ℂ] ℂ)) U)
    (σ : Representation ℂ (WithConv (A →ₐ[ℂ] ℂ)) V)
    (ω : Representation ℂ (WithConv (A →ₐ[ℂ] ℂ)) W)
    (hd : ∀ p z, (pointRepresentation d) p z = (σ.tprod ω) p z)
    (he : ∀ p z, (pointRepresentation e) p z = (τ.tprod ω) p z)
    (F : ((pointRepresentation c).dual.tprod σ).IntertwiningMap τ)
    (hF : Function.Surjective F)
    (X : compactLie) (D : AlgebraicGroupLieAlgebra ℂ A)
    (hα : ∀ Y, (letI := c; lieAction symmetricTracefree D Y) = ⁅X,Y⁆)
    (hβ : ∀ v w, (letI := d; lieAction (V ⊗[ℂ] W) D (v ⊗ₜ[ℂ] w)) = ⁅X,v⁆ ⊗ₜ[ℂ] w)
    (hF' : ∀ φ v, F ((-((LieModule.toEnd ℂ compactLie symmetricTracefree X).dualMap φ)) ⊗ₜ[ℂ] v) +
      F (φ ⊗ₜ[ℂ] ⁅X,v⁆) = ⁅X,F (φ ⊗ₜ[ℂ] v)⁆) :
    ∀ u w, (letI := e; lieAction (U ⊗[ℂ] W) D (u ⊗ₜ[ℂ] w)) = ⁅X,u⁆ ⊗ₜ[ℂ] w :=
  plane_lowerTensor_differential (B := A) (U := U) (V := V) (W := W) sep c d e F.toLinearMap hF
    (plane_contraction_colinear sep c d e τ σ ω hd he F) X D hα hβ hF'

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

set_option maxHeartbeats 8650000 in
set_option cleanup.letToHave false in
/-- Raised degree at the prescribed plane wall. The inducing
evaluation is preserved when the active type is replaced by the
lower degree, including the line sign and all other factors. -/
theorem prescribedPlaneLineWall_raised_nonzero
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
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card) (t : J → ℂ) (v : ℂ)
    (p : Fin R) (q : Fin b) (sgn : Bool)
    (hc : ∀ j l : Fin 3, signedWeight wallSplit (planeAxis j) = signedWeight wallSplit (planeAxis l))
    (hgrade : wallSplit (planeFrame (.inl 2)) ≠ 0)
    (hactive : ∀ j : Fin 3, (if ε (planeFrame (.inl j)) then -wallSplit (planeFrame (.inl j)) else wallSplit (planeFrame (.inl j))) = wallSplit (planeFrame (.inl 2)))
    (hother : ∀ j : {j : Fin r // j ∉ Set.range (prescribedPlaneLineAxes e p q)},
      |if ε (planeFrame (.inr j)) then -wallSplit (planeFrame (.inr j)) else wallSplit (planeFrame (.inr j))| ≠ |wallSplit (planeFrame (.inl 2))|)
    (cα : TauCeti.Comodule ℂ (WallCoordinate wallSplit) symmetricTracefree)
    (hα : ∀ g Y, (ρ cα) g Y = planeOrthogonalCongruence (planeWallActiveMatrix planeFrame wallSplit ε g)
      (planeWallActiveMatrix_orthogonal planeFrame wallSplit ε (wallSplit (planeFrame (.inl 2))) hgrade hactive hother g) Y)
    (hDα : ∀ (X : compactLie) (D : AlgebraicGroupLieAlgebra ℂ (WallCoordinate wallSplit)),
      (lemma47SplitLeviPair wallSplit).inclusion D = j₀ hc X.val →
      ∀ Y : symmetricTracefree, (letI := cα; lieAction symmetricTracefree D Y) = ⁅X,Y⁆)
    (G : K →* O) (hG : ∀ g, (G g).val.val = planeWallActiveMatrix planeFrame wallSplit ε g)
    {W₀ : Type} [AddCommGroup W₀] [Module ℂ W₀]
    (ω : Representation ℂ K W₀)
    [LieRingModule planeLie Z.V] [LieModule ℂ planeLie Z.V]
    (k : ℕ) (hk : 2 ≤ k)
    (hs : PlaneFibreSmallWeights (D := Z.V) k)
    (x₀ t₀ : ℂ)
    (hP : ∀ (Y : planeParabolic) z, ev Z false ((V Z false).action (j₀ hc Y.val) z) =
      normalizedPlaneInducingAction (planeUntwistedAction (D := Z.V)) x₀ t₀ Y (ev Z false z))
    (hP' : ∀ (Y : oppositePlaneParabolic) z, ev Z true ((V Z true).action (j₀ hc Y.val) z) =
      normalizedOppositePlaneInducingAction (planeUntwistedAction (D := Z.V)) x₀ t₀ Y (ev Z true z))
    (hsep : ∀ z z', (∀ g, ev Z false (π g z) = ev Z false (π g z')) → z = z')
    {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (c : RationalRepresentation A₃ M) :
    let ringRaised : LieRingModule compactLie M := LieRingModule.compLieHom M
      ((originalCompactMatrixAction 3 c).comp compactLie.incl)
    let lieRaised : LieModule ℂ compactLie M := LieModule.compLieHom M
      ((originalCompactMatrixAction 3 c).comp compactLie.incl)
    ∀ (P : LieSubmodule ℂ compactLie M)
    [LieModule.IsIrreducible ℂ compactLie P]
    (hPstab : ∀ g : O, ∀ z ∈ P, atPoint (P₃ g.val).ofConv c z ∈ P)
    (eigenvalue : ℂ) (hEigenSquare : eigenvalue^2 = 1) (hEigen : ∀ z, atPoint (P₃ (-(1 : G₀))).ofConv c z = eigenvalue • z)
    (u₀ : P) (Pu₀ : compact_sl2.HasPrimitiveVectorWith u₀ (2 * (((k+1 : ℕ) : ℂ))))
    (T : V Z false ⟶ V Z true)
    (F : (Representation.tprod ((planeNativeOrthogonalType c P.toSubmodule hPstab).comp G)
      ω).IntertwiningMap π)
    (hF : (ev Z false).comp F.toLinearMap ≠ 0)
    {M₀ : Type} [AddCommGroup M₀] [Module ℂ M₀]
    (cM : TauCeti.Comodule ℂ (WallCoordinate wallSplit) M₀)
    (I₀ : (Representation.tprod ((planeNativeOrthogonalType c P.toSubmodule hPstab).comp G)
      ω).IntertwiningMap (ρ cM))
    (hI₀ : Function.Injective I₀)
    (hI₀L : ∀ (X : compactLie) (z : P) (w : W₀)
      (D : AlgebraicGroupLieAlgebra ℂ (WallCoordinate wallSplit)),
      (lemma47SplitLeviPair wallSplit).inclusion D = j₀ hc X.val →
      (letI := cM; lieAction M₀ D (I₀ (z ⊗ₜ[ℂ] w))) = I₀ ((⁅X,z⁆ : P) ⊗ₜ[ℂ] w))
    (jNew : K →* matrixBlockPoints lab)
    (hjNew : ∀ z, matrixBlockPointsEmbedding lab (jNew z) =
      (originalNativeSymplecticMatrixCoordinates r).points (wallSignCompactPoint ε) *
        lemma47SignedWallNativePoint wallSplit z *
        ((originalNativeSymplecticMatrixCoordinates r).points (wallSignCompactPoint ε))⁻¹)
    (ω₀ : Representation ℂ Hₛ W₀)
    (hω : ω = ω₀.comp ((MonoidHom.snd _ _).comp ((matrixBlockPoints_activeEquiv lab act).toMonoidHom.comp jNew)))
    (hZcircle : ∀ (z : ℂˣ) (j : ℤ) (u : Z.V), ⁅planeH,u⁆ = (j : ℂ) • u →
      atPoint (lemma47PlaneDiagonalProbe e d hd he p z) Z.coaction u = ((z ^ j : ℂˣ) : ℂ) • u)
    (hZadj : ∀ (g : K₀) z, ⁅planeH,(ρ Z.coaction) g z⁆ =
      (planeOrthogonalGenericMatrix.map ((prescribedPlaneFineProjection e d hd he p) g).ofConv).det •
        (ρ Z.coaction) g ⁅planeH,z⁆)
    (hnorm : PrescribedPlaneLowestNormalization e d hd he S s href i t v p q sgn Z k T)
    (hnum : x₀ - t₀ - ((k : ℂ) + 1) / 2 ≠ 0),
    let T₀ := restrictMorphismToAllPoints («X» := V Z false) (Y := V Z true) T
    T₀.comp F ≠ 0 := by
  classical
  intro ringRaised lieRaised P _ hPstab eigenvalue hEigenSquare hEigen u₀ Pu₀ T F hF M₀ _ _ cM
    I₀ hI₀ hI₀L jNew hjNew ω₀ hω hZcircle hZadj hnorm hnum T₀
  let Γ := (V Z false).action.comp (j₀ hc)
  let Γ' := (V Z true).action.comp (j₀ hc)
  let α := ρ cα
  let σ : Representation ℂ K P := (planeNativeOrthogonalType c P.toSubmodule hPstab).comp G
  letI : LieRingModule compactLie (S₃ k) := LieRingModule.compLieHom _ (baseAction k)
  letI : LieModule ℂ compactLie (S₃ k) := LieModule.compLieHom _ (baseAction k)
  obtain ⟨U,u,cU,hU,hIr,Pu,hCU,hCUEigen,τ₁,hτ₁,E,hELVal⟩ :=
    exists_planeOrthogonalRaisedComparison («V» := M) c k (by omega)
      eigenvalue hEigenSquare hEigen P hPstab u₀ Pu₀
  letI := hIr
  let P' := targetSubmodule (k : ℂ) u
  let τ : Representation ℂ K U := (planeNativeOrthogonalType cU U.toSubmodule hU).comp G
  let τ' : Representation ℂ K P' := τ₁.comp G
  letI : LieRingModule compactLie P.toSubmodule :=
    inferInstanceAs (LieRingModule compactLie P)
  have hEL (X : compactLie) (z : P') : (E ⁅X,z⁆ : P) = ⁅X,(E z : P)⁆ :=
    Subtype.ext (hELVal X z)
  let E' : (τ'.tprod ω).Equiv (σ.tprod ω) :=
    Representation.Equiv.mk (TensorProduct.congr E.toLinearEquiv (LinearEquiv.refl ℂ W₀))
      (fun g ↦ by
        apply TensorProduct.ext'
        intro z w
        exact congrArg (fun x ↦ x ⊗ₜ[ℂ] ω g w) (E.toIntertwiningMap.isIntertwining _ _ (G g) z))
  let I' := I₀.comp E'.toIntertwiningMap
  have hi' : Function.Injective I' := hI₀.comp E'.toLinearEquiv.injective
  have hα' : α = planeOrthogonalSymmetric.comp G := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    change ((ρ cα) g Y).val = (planeOrthogonalSymmetric (G g) Y).val
    rw [hα]
    change _ = (G g).val.val * Y.val * (G g).val.val.transpose
    rw [hG] <;> rfl
  have hτ' (g : K) (z : P') : (τ' g z).val = (α.tprod τ) g z.val := by
    rw [hα']
    exact hτ₁ (G g) z
  letI : FiniteDimensional ℂ (S₃ k) :=
    Module.Finite.of_surjective (SymmetricPower.mk ℂ (Fin k) (Fin 3 → ℂ))
      (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin k) (Fin 3 → ℂ)))
  letI : FiniteDimensional ℂ U := inferInstanceAs (FiniteDimensional ℂ U.toSubmodule)
  obtain ⟨B,hB,hBL⟩ := planeSource_contraction_with_differential («K» := K) (U := ↥U) (ρ cα) τ k (by omega) u Pu τ' hτ'
  let sep := lemma47WallCompactAlgebraicPointsSeparate wallSplit
  have hsep' : SeparatingPointFamily (fun p : K ↦ p.ofConv) := fun _ _ h ↦ sep _ _ (fun p ↦ h (toConv p))
  letI : AddCommGroup (P' ⊗[ℂ] W₀) :=
    TensorProduct.addCommGroup (R := ℂ) (M := ↥P') (N := W₀)
  let I₁ : (τ'.tprod ω).IntertwiningMap ((ρ cM).comp (MonoidHom.id K)) :=
    ⟨I'.toLinearMap, fun g ↦ I'.isIntertwining' g⟩
  have hi₁ : Function.Injective I₁ := hi'
  obtain ⟨c₁,hc₁⟩ := coaction_of_injective (B := WallCoordinate wallSplit) (G := K)
    («V» := P' ⊗[ℂ] W₀) (W := M₀) (MonoidHom.id K) hsep' cM (τ'.tprod ω) I₁ hi₁
  have hCompactAction₁ (p : K) (z : P' ⊗[ℂ] W₀) :
      (ρ c₁) p z = (τ'.tprod ω) p z := hc₁ p z
  have lower := @exists_lowerTensor_coaction (WallCoordinate wallSplit)
    symmetricTracefree ↥U ↥P' W₀ M₀ _ _ _ _ _ _ _
    (AddSubgroupClass.toAddCommGroup P') (SubmoduleClass.module P') _ _ _ _ sep cα cM τ τ' ω
  have lower' := lower I' hi'
  obtain ⟨c₀,hc₀⟩ := lower' B hB
  have hCompactAction (p : K) (z : U ⊗[ℂ] W₀) :
      (ρ c₀) p z = (τ.tprod ω) p z :=
    congrArg (fun rep : Representation ℂ K (U ⊗[ℂ] W₀) ↦ rep p z) hc₀
  have hD₁ (X : compactLie) (D : AlgebraicGroupLieAlgebra ℂ (WallCoordinate wallSplit))
      (hD : (lemma47SplitLeviPair wallSplit).inclusion D = j₀ hc X.val) (z : P') (w : W₀) :
      (letI := c₁; lieAction _ D (z ⊗ₜ[ℂ] w)) = ⁅X,z⁆ ⊗ₜ[ℂ] w := by
    have hcol : (I'.toLinearMap.rTensor (WallCoordinate wallSplit)).comp c₁.coact = cM.coact.comp I'.toLinearMap :=
      colinear_of_algebraicPoints sep (c := c₁) (d := cM) I'.toLinearMap (fun p y ↦
        (congrArg (fun a ↦ I' a) (hc₁ (toConv p) y)).trans (I'.isIntertwining _ _ (toConv p) y))
    letI : TauCeti.Comodule ℂ (WallCoordinate wallSplit) (P' ⊗[ℂ] W₀) := c₁
    letI : TauCeti.Comodule ℂ (WallCoordinate wallSplit) M₀ := cM
    let J' : TauCeti.Comodule.Hom ℂ (WallCoordinate wallSplit) (P' ⊗[ℂ] W₀) M₀ := ⟨I'.toLinearMap,hcol⟩
    apply hi'
    have hTensor (a : P') : I' (a ⊗ₜ[ℂ] w) = I₀ (E a ⊗ₜ[ℂ] w) := rfl
    calc
      I' (lieAction _ D (z ⊗ₜ[ℂ] w)) = lieAction M₀ D (I' (z ⊗ₜ[ℂ] w)) :=
        (differential_natural D J' (z ⊗ₜ[ℂ] w)).symm
      _ = lieAction M₀ D (I₀ (E z ⊗ₜ[ℂ] w)) := congrArg (lieAction M₀ D) (hTensor z)
      _ = I₀ (⁅X,E z⁆ ⊗ₜ[ℂ] w) := hI₀L X (E z) w D hD
      _ = I' (⁅X,z⁆ ⊗ₜ[ℂ] w) :=
        (congrArg (fun a : P ↦ I₀ (a ⊗ₜ[ℂ] w)) (hEL X z).symm).trans (hTensor _).symm
  have diff := @plane_lowerTensor_compact_action (WallCoordinate wallSplit)
    ↥U ↥P' W₀ _ _ _ _ _ _
    (AddSubgroupClass.toAddCommGroup P') (SubmoduleClass.module P') _ _ _ _ sep cα c₁ c₀ τ τ' ω
  have diff' := diff hCompactAction₁ hCompactAction
  have diffB := diff' B hB
  have hD₀ (X : compactLie) (D : AlgebraicGroupLieAlgebra ℂ (WallCoordinate wallSplit))
      (hD : (lemma47SplitLeviPair wallSplit).inclusion D = j₀ hc X.val) (z : U) (w : W₀) :
      (letI := c₀; lieAction _ D (z ⊗ₜ[ℂ] w)) = ⁅X,z⁆ ⊗ₜ[ℂ] w :=
    diffB X D (hDα X D hD) (hD₁ X D hD) (hBL X) z w
  have compactTangent (X : compactLie) :
      ∃ D, (lemma47SplitLeviPair wallSplit).inclusion D = j₀ hc X.val := by
    obtain ⟨D,hD,_⟩ := exists_wallCompactTangent_of_signedExchange planeFrame ε wallSplit X.val
      (by rw [(LieAlgebra.Orthogonal.mem_so (Fin 3) ℂ X.val).mp X.property,neg_neg]) (j₀ hc X.val).property
    exact ⟨D,Subtype.ext hD⟩
  letI : AddCommGroup (U ⊗[ℂ] W₀) :=
    TensorProduct.addCommGroup (R := ℂ) (M := ↥U) (N := W₀)
  have hK (side : Bool) (L : (τ.tprod ω).IntertwiningMap (ρ (V Z side).coaction))
      (X : compactLie) (u : U) (w : W₀) :
      (V Z side).action (j₀ hc X.val) (L (u ⊗ₜ[ℂ] w)) = L (⁅X,u⁆ ⊗ₜ[ℂ] w) := by
    let D := (compactTangent X).choose
    have hTangent := (compactTangent X).choose_spec
    have act₀ := plane_pair_action_of_compact_differential (B := WallCoordinate wallSplit)
      (P := lemma47SplitLeviPair wallSplit) (U := ↥U ⊗[ℂ] W₀) (V Z side)
      c₀ (τ.tprod ω) sep hCompactAction
    have hact₀ := act₀ L D (j₀ hc X.val) hTangent
    exact hact₀ (u ⊗ₜ[ℂ] w) (⁅X,u⁆ ⊗ₜ[ℂ] w) (hD₀ X D hTangent u w)
  have hK₁ (L : (τ'.tprod ω).IntertwiningMap π) (X : compactLie) (u : P') (w : W₀) :
      Γ X.val (L (u ⊗ₜ[ℂ] w)) = L (⁅X,u⁆ ⊗ₜ[ℂ] w) := by
    let D := (compactTangent X).choose
    have hTangent := (compactTangent X).choose_spec
    have act₁ := plane_pair_action_of_compact_differential (B := WallCoordinate wallSplit)
      (P := lemma47SplitLeviPair wallSplit) (U := ↥P' ⊗[ℂ] W₀) (V Z false)
      c₁ (τ'.tprod ω) sep hCompactAction₁
    have hact₁ := act₁ L D (j₀ hc X.val) hTangent
    exact hact₁ (u ⊗ₜ[ℂ] w) (⁅X,u⁆ ⊗ₜ[ℂ] w) (hD₁ X D hTangent u w)
  have hN (L : (τ.tprod ω).IntertwiningMap π) :
      (ev Z true).comp (T₀.comp L).toLinearMap = (ev Z false).comp L.toLinearMap := by
    apply TensorProduct.ext'
    intro u' w
    let A := L.toLinearMap.comp ((TensorProduct.mk ℂ U W₀).flip w)
    exact hnorm hc u Pu A (fun X u ↦ (hK false L X u w).symm) u'
  have hΓ (g : K) (Y : symmetricTracefree) (z : (V Z false).V) :
      π g (Γ Y.val z) = Γ ((ρ cα) g Y).val (π g z) := by
    let X := atPoint g.ofConv (lemma47SplitLeviPair wallSplit).adjoint (j₀ hc Y.val)
    let M := planeWallActiveMatrix planeFrame wallSplit ε g
    have hMatrix : ((ρ cα) g Y).val = M * Y.val * M.transpose :=
      congrArg (fun B : symmetricTracefree ↦ B.val) (hα g Y)
    have hAdj := planeWallAdjoint_atPoint planeFrame wallSplit ε (wallSplit (planeFrame (.inl 2)))
      hgrade hactive hother hc g Y.val
    have hLie : X = j₀ hc (M * Y.val * M.transpose) := hAdj
    have hAct : π g (Γ Y.val z) = (V Z false).action X (π g z) :=
      (V Z false).atPoint_action g.ofConv (j₀ hc Y.val) z
    exact hAct.trans (congrArg (fun A ↦ (V Z false).action A (π g z))
      (hLie.trans (congrArg (j₀ hc) hMatrix.symm)))
  have hT (Y : Mat) (z : (V Z false).V) : T₀ (Γ Y z) = Γ' Y (T₀ z) :=
    (Representations.morphism_intertwines (X := V Z false) (Y := V Z true) T).1 (j₀ hc Y) z
  have hRaised : Function.Injective (IntertwiningMap.llcomp (τ'.tprod ω) π π' T₀) := by
    have hWall := prescribedPlaneLineWall_raised_after_fine_comparison (n := n)
      e d hd he S s href i t v p q sgn Z hc G hG (W₀ := W₀) ω jNew hjNew ω₀ hω
      k hk hs eigenvalue hEigenSquare cU
    have hTypes := hWall U hU hCU hCUEigen u Pu (M := M) c P hPstab hEigen u₀ Pu₀ τ₁ hτ₁ E
    have hLower := hTypes hEL c₀
    have hSymmetric := hLower hc₀ cα
    have hOperator := hSymmetric hα' hZcircle hZadj T₀ hT hsep hΓ
    exact hOperator x₀ t₀ hP hP' hK hK₁ hN hnum
  exact plane_comp_nonzero_of_equiv (G := K) E' F T₀ (ev Z false) hF hRaised

end ClassicalFPP.SectionFour
