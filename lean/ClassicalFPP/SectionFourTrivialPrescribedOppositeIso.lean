import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.SectionFourTrivialAssociatedOppositeTransport
import ClassicalFPP.SectionFourTrivialOppositeFlagCoordinates
import ClassicalFPP.SectionFourTrivialSplitMixedNormalization

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option cleanup.letToHave false
set_option maxRecDepth 2200

variable {n m R j b : ℕ}

local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "G" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation:max "B" a:arg => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a
local notation "P" => originalSymplecticCartanPair n
local notation "κ" => complexPointHom C
local notation:max "ρ" c:arg => ((pointRepresentation c).comp κ)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation:max "q" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "p" a:arg => lemma47OriginalSplitLeviProjection n a
local notation:max "N" a:arg => lemma47SplitNormalizedData a

private local instance : IsKilling ℝ G := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] G) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "slen" => (complementaryWallTimes x E).card
local notation:max "χ" t:arg => lemma47SplitDeterminantParameters x d t

variable
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : PairModule (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))

local notation:max "T" t:arg => ((N x).parameterFunctor (χ t) (P).preservesBracket).obj Z
local notation:max "Std" t:arg v:arg a:arg =>
  prescribedComplementaryStandardModule e d hd he S s href Z t v a

variable (U : Z.V ≃ₗ[ℂ] Z.V)
    (hU : ∀ (X Y : lemma47OriginalSplitLeviLie n
        (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) (v : Z.V),
      X.val = complexificationLieEquiv (originalSymplecticCartanPair n).theta Y.val →
        U (Z.action X v) = Z.action Y (U v))
    (hUc : Z.coact.comp U.toLinearMap =
      (U.toLinearMap.rTensor (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate
        (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d))).comp Z.coact)

include U hU hUc in
private theorem exists_associatedOppositeIso (y : Fin n → ℝ)
    (hpart : ∀ i j : Ax, w y i = w y j ↔ w x i = w x j)
    (D : AssociatedFineCoefficient (n := n) (m := m) (R := R) (j := j) (b := b) e d y hpart Z)
    (hy : y = -x) (t' : J → ℂ) :
    let V : PairModule.{0} (P).algebraicPair := T (-t')
    let W : PairModule.{0} (P).algebraicPair :=
      ((N y).parameterFunctor (lemma47AssociatedDeterminantParameters e y t')
        (P).preservesBracket).obj D.inducing
    Nonempty (V ≅ W) := by
  subst y
  let a := lemma47AssociatedDeterminantParameters e (-x) t'
  let H := U.trans D.equiv
  let r := lemma47SplitOppositeParabolicEquiv x
  have hZ (Y : q (-x)) (z : Z.V) :
      H (Z.action (p x (r Y)) z) = D.inducing.action (p (-x) Y) (H z) := by
    change D.equiv (U (Z.action (p x (r Y)) z)) = _
    have h := hU (p x (r Y)) (samePartitionLeviHom x (-x) hpart (p (-x) Y)) z
      (lemma47SplitOpposite_projection x Y)
    rw [h]
    exact D.lie (p (-x) Y) (U z)
  have hK : D.inducing.coact.comp H.toLinearMap =
      (TensorProduct.map H.toLinearMap D.compact.toBialgHom.toAlgHom.toLinearMap).comp Z.coact := by
    change (D.inducing.coact.comp D.equiv.toLinearMap).comp U.toLinearMap = _
    rw [D.coact, LinearMap.comp_assoc, hUc, ← LinearMap.comp_assoc,
      show U.toLinearMap.rTensor (B x) = TensorProduct.map U.toLinearMap LinearMap.id from rfl,
      ← TensorProduct.map_comp, LinearMap.comp_id] <;> rfl
  let X := pairCharacterTwist (χ (-t')) ((N x).inflationFunctor.obj Z)
  let Y := pairCharacterTwist a ((N (-x)).inflationFunctor.obj D.inducing)
  have hLie (Y' : q (-x)) (z : Z.V) : H (X.action (r Y') z) = Y.action Y' (H z) := by
    let α₀ := (N x).halfDensity.differential (r Y') + (χ (-t')).differential (r Y')
    let α₁ := (N (-x)).halfDensity.differential Y' + a.differential Y'
    let u₀ := Z.action (p x (r Y')) z
    let u₁ := D.inducing.action (p (-x) Y') (H z)
    have hStart : H (X.action (r Y') z) = H (u₀ + α₀ • z) :=
      congrArg (fun u : Z.V ↦ H u) ((N x).parameterFibre_action (χ (-t')) Z (r Y') z)
    have hEnd : Y.action Y' (H z) = u₁ + α₁ • H z :=
      (N (-x)).parameterFibre_action a D.inducing Y' (H z)
    have hα : α₀ = α₁ := congrArg₂ (· + ·)
      (lemma47SplitOpposite_halfDensity x Y') (lemma47SplitOpposite_parameter e d t' Y')
    have hu : H u₀ = u₁ := hZ Y' z
    calc
      _ = H (u₀ + α₀ • z) := hStart
      _ = u₁ + α₁ • H z := by rw [map_add, map_smul, hu, hα]
      _ = _ := hEnd.symm
  have hCoact : Y.coact.comp H.toLinearMap =
      (TensorProduct.map H.toLinearMap D.compact.toBialgHom.toAlgHom.toLinearMap).comp X.coact := by
    have hc₀ : X.coact = Z.coact :=
      congrArg (fun c : TauCeti.Comodule ℂ (B x) Z.V ↦ c.coact)
        ((N x).parameterFibre_coaction_eq (χ (-t')) Z rfl)
    have hc₁ : Y.coact = D.inducing.coact :=
      congrArg (fun c : TauCeti.Comodule ℂ (B (-x)) D.inducing.V ↦ c.coact)
        ((N (-x)).parameterFibre_coaction_eq a D.inducing rfl)
    let M := TensorProduct.map H.toLinearMap D.compact.toBialgHom.toAlgHom.toLinearMap
    calc
      _ = D.inducing.coact.comp H.toLinearMap :=
        congrArg (fun f : D.inducing.V →ₗ[ℂ] (D.inducing.V ⊗[ℂ] B (-x)) ↦ f.comp H.toLinearMap) hc₁
      _ = M.comp Z.coact := hK
      _ = _ := congrArg (fun f : Z.V →ₗ[ℂ] (Z.V ⊗[ℂ] B x) ↦ M.comp f) hc₀.symm
  have hIso := (N x).exists_parameterIso_of_associated_central_conjugacy
    (N (-x)) (P).preservesBracket (χ (-t')) Z a D.inducing
    (compactCoordinateAlgebraicPointsSeparate n) (originalCartanCompactPoint n)
    (originalCartanCompactPoint_central n) D.compact.toLinearEquiv
    (congrArg (fun f ↦ f.toCoalgHom.toLinearMap) D.restriction)
    r (fun Y' ↦ originalCartanCompactPoint_adjoint n Y'.val) H hLie hCoact
  exact hIso.elim (fun F _ ↦ ⟨F⟩)

include U hU hUc in
/-- The last member of the prescribed sequence is the Hermitian-dual
standard module, expressed on its original opposite flag. -/
theorem exists_prescribedComplementaryOppositeIso (t : J → ℂ) (v : ℂ) :
    Nonempty (T (-(plateauTrivialLineParameters S t v)) ≅ Std t v (.some (Fin.last slen))) :=
  exists_associatedOppositeIso e d Z U hU hUc (s.descendingFlag (Fin.last slen))
    (prescribedComplementaryFlags_associated e d S s href (.some (Fin.last slen)))
    (prescribedFineCoefficient e d hd he S s href Z (.some (Fin.last slen)))
    s.descendingFlag_last (plateauTrivialLineParameters S t v)

end ClassicalFPP.SectionFour
