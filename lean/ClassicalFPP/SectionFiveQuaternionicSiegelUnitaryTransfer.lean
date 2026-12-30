import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFiveQuaternionicSiegelTwistedTransfer
import ClassicalFPP.SectionFiveQuaternionicUnitaryWitnessTypes
import ClassicalFPP.SectionFiveQuaternionicSignedDominance

/-! Unitary directional witnesses and the actual selected quaternionic Siegel module. -/

noncomputable section
open Langlands.HarishChandra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local irreducible] originalQuaternionicCoordinateWeight originalQuaternionicCompactWeightEquiv

private theorem folded_coordinates {r s : ℕ} (a : Weight r) (b : Weight s) :
    quaternionicUnitaryCoordinateWeight r s (quaternionicUnitaryWeight a b) =
      originalQuaternionicCoordinateWeight r s
        (Sum.elim (fun i ↦ (a i : ℂ) + (r + 1 : ℕ))
          (fun j ↦ (b j : ℂ) + (s + 1 : ℕ))) := by
  exact congrArg (originalQuaternionicCoordinateWeight r s)
    (funext fun i ↦ by cases i <;> simp [quaternionicUnitaryWeight, Nat.cast_add, add_assoc])

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
local notation "hε" => signaturePlaneSign_square (Fin (p + 1)) (Fin (q + 1))
local notation "P" => originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)
local notation "D" => originalQuaternionicCompactWeightData (p + 1) (q + 1)
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra (p + 1) (q + 1)
local notation "W" => originalQuaternionicCoordinateWeight (p + 1) (q + 1)
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

variable (α : Weight (p + 1)) (β : Weight (q + 1)) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin (p + 1) ⊕ Fin (q + 1))
  (X : HC.{0} (quaternionicSymplecticPresentation (p + 1) (q + 1)).pair)
  (I : ABPTV.BottomLayerInput (quaternionicSiegelBottomLayerCartan α β hα hβ i₀) X)
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)))
local notation "Q" => quaternionicSiegelProperParabolic (p + 1) (q + 1) α β hα hβ i₀
local notation "C" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "Z" => I.selectedLevi h23
local notation "χ" => (Q).determinantPairCharacter
local notation "κ" => parabolicCharacterWeight (C) (χ)
local notation "T" => pairCharacterTwist (χ) (Z).inducing
local notation "Y" => quaternionicSiegelUnitaryModule (p + 1) (q + 1) α β hα hβ i₀ (T)

/-- The actual determinant shift gives the prescribed unitary weight for every pair of rows. -/
theorem quaternionicSiegel_twisted_weight_coordinates (a : Weight (p + 1)) (b : Weight (q + 1)) :
    (Z).lowestWeight +
        ((show (C).Weight from originalQuaternionicRowWeight (p + 1) (q + 1) a b) - I.weight) + κ =
      quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) (quaternionicUnitaryWeight a b) := by
  let η : (C).Weight := originalQuaternionicRowWeight (p + 1) (q + 1) a b
  let L : (Fin (p + 1) ⊕ Fin (q + 1) → ℂ) →ₗ[ℂ] (C).Weight := (W).toLinearMap
  let u : Fin (p + 1) ⊕ Fin (q + 1) → ℂ := Sum.elim (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
  let v : Fin (p + 1) ⊕ Fin (q + 1) → ℂ :=
    Sum.elim (fun _ ↦ ((q + 1 : ℕ) : ℂ)) (fun _ ↦ ((p + 1 : ℕ) : ℂ))
  let c : Fin (p + 1) ⊕ Fin (q + 1) → ℂ := fun _ ↦ ((p + 1 + (q + 1) + 1 : ℕ) : ℂ)
  have hη : η = L u := (originalQuaternionicCoordinateWeight_factors (p + 1) (q + 1)
    (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))).symm
  have hn : (C).noncompactShift = L v :=
    quaternionicSiegel_noncompactShift (p + 1) (q + 1) α β hα hβ i₀ (C)
  have hc : κ = L c := quaternionicSiegel_determinantWeight (p + 1) (q + 1) α β hα hβ i₀ (C)
  have hbase : (Z).lowestWeight + (η - I.weight) = η - (C).noncompactShift := by
    calc
      _ = ((Z).lowestWeight + (C).noncompactShift) + (η - I.weight) - (C).noncompactShift := by abel
      _ = I.weight + (η - I.weight) - (C).noncompactShift :=
        congrArg (fun w : (C).Weight ↦ w + (η - I.weight) - (C).noncompactShift) (Z).weight_shift.symm
      _ = _ := by abel
  have hrows : u - v + c = Sum.elim (fun i ↦ (a i : ℂ) + (p + 1 + 1 : ℕ))
      (fun j ↦ (b j : ℂ) + (q + 1 + 1 : ℕ)) := by
    funext i
    cases i <;> simp only [u, v, c, Pi.add_apply, Pi.sub_apply, Sum.elim_inl,
      Sum.elim_inr, Nat.cast_add, Nat.cast_one] <;> ring
  calc
    _ = η - (C).noncompactShift + κ := congrArg (fun w : (C).Weight ↦ w + κ) hbase
    _ = L u - L v + L c := congrArg₂ (· + ·) (congrArg₂ (· - ·) hη hn) hc
    _ = L (u - v) + L c := congrArg (fun w : (C).Weight ↦ w + L c) (map_sub L u v).symm
    _ = L (u - v + c) := (map_add L (u - v) c).symm
    _ = L (Sum.elim (fun i ↦ (a i : ℂ) + (p + 1 + 1 : ℕ))
        (fun j ↦ (b j : ℂ) + (q + 1 + 1 : ℕ))) := congrArg L hrows
    _ = _ := (folded_coordinates a b).symm

/-- Above content one, a negative shifted type transfers from the actual unitary module
whenever its prescribed compact weight is lowest in the same selected determinant twist. -/
theorem quaternionicSiegel_unitary_negative_transfer
    (a : Weight (p + 1)) (b : Weight (q + 1)) (ha : Antitone a) (hb : Antitone b)
    (hlow : ∃ σ : LeviCompactType B, (C).IsLeviLowest (T) σ
      (quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) (quaternionicUnitaryWeight a b)))
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation (p + 1) (q + 1)) X) (hH : H.Nondegenerate)
    (f : (Z).LeviForm) (hf : f.toForm.Nondegenerate)
    (F : UnitarySignatureContext (originalQuaternionicSiegelPair (p + 1) (q + 1)) (p + 1) (q + 1))
    (hcompact : ∀ μ hμ, (compactUnitaryFactorCoordinates (p + 1) (q + 1)).HasHighestWeight
      (F.compactType μ hμ) μ)
    (K : (Y).InvariantHermitianForm F.conjugation)
    (hform : ∀ x y : (Z).inducing.V, K.toForm x y = f.toForm x y)
    (direction : UnitaryDirection) (i : Fin (p + 1)) (j : Fin (q + 1))
    (hpos : F.PositiveOnModule (Y) K (quaternionicUnitaryWeight a b))
    (hwit : F.NegativeOnModule (Y) K ((quaternionicUnitaryWeight a b).shift direction i j))
    (hc : 1 < content (sites a b) (if direction = .plus then site b j else site a i)) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation (p + 1) (q + 1)) D X) := by
  let hall := quaternionicSiegel_directional_witness_types (p + 1) (q + 1) α β hα hβ i₀
    (C) (T) F hcompact K (quaternionicUnitaryWeight a b) direction i j hpos hwit
  have hshift := hall.choose_spec.choose
  let d := hall.choose_spec.choose_spec
  let σ₀ := d.choose
  let σ₁ := d.choose_spec.choose
  have hd := d.choose_spec.choose_spec
  let hvectors := hd.2.2.2.2
  let u := hvectors.choose
  have hu := hvectors.choose_spec.1
  let hnegative := hvectors.choose_spec.2
  let v := hnegative.choose
  have hv := hnegative.choose_spec.1
  have hop := hnegative.choose_spec.2.2.2
  let s := if direction = .plus then Sum.inl i else Sum.inr i
  let t := if direction = .plus then Sum.inr j else Sum.inl j
  let η : (C).Weight := originalQuaternionicRowWeight (p + 1) (q + 1) a b
  let Δ : (C).Weight := originalQuaternionicSignedShift (p + 1) (q + 1) s t
  have hadmissible := quaternionicUnitaryWeight_shift_admissible a b ha hb direction i j hshift hc
  have hlowest : (C).IsLeviLowest (T) σ₀
      (quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) (quaternionicUnitaryWeight a b)) :=
    ⟨hd.1, hd.2.2.1, hlow.choose_spec.2.2⟩
  have hw₀ := quaternionicSiegel_twisted_weight_coordinates p q α β hα hβ i₀ X I h23 a b
  have hlowest₀ := Eq.mpr (congrArg ((C).IsLeviLowest (T) σ₀) hw₀) hlowest
  have hw₁ : (Z).lowestWeight + (η + Δ - I.weight) + κ =
      quaternionicUnitaryCoordinateWeight (p + 1) (q + 1)
        ((quaternionicUnitaryWeight a b).shift direction i j) := by
    calc
      _ = ((Z).lowestWeight + (η - I.weight) + κ) + Δ := by abel
      _ = (show (C).Weight from
          quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) (quaternionicUnitaryWeight a b)) + Δ :=
        congrArg (fun w : (C).Weight ↦ w + Δ) hw₀
      _ = _ := (quaternionicUnitaryCoordinateWeight_shift (p + 1) (q + 1)
        (quaternionicUnitaryWeight a b) direction i j).symm
  have hhighest₁ := Eq.mpr (congrArg ((C).IsLeviHighestWeight σ₁) hw₁) hd.2.2.2.1
  let u₀ : σ₀.isotypic (T).coaction := ⟨u, hu⟩
  let v₀ : σ₁.isotypic (T).coaction := ⟨v, hv⟩
  have hopposite : (f.toForm u u).re * (f.toForm v v).re < 0 :=
    (congrArg₂ (fun x y : ℂ ↦ x.re * y.re < 0) (hform u u) (hform v v)).mp hop
  exact quaternionicSiegel_twisted_signed_shifted_indefinite p q α β hα hβ i₀ X I h23
    a b ha hb s t hadmissible.1 hadmissible.2 H hH f hf σ₀ σ₁ hlowest₀ hd.2.1 hhighest₁
    (originalQuaternionicRowWeight_compactDominant (p + 1) (q + 1) (C) a b ha hb)
    (originalQuaternionicSignedWeight_compactDominant (p + 1) (q + 1) (C) a b s t
      hadmissible.1 hadmissible.2) u₀ v₀ hopposite

/-- Above content one, a directional witness transfers from the actual unitary module
whenever its prescribed compact weight is lowest in the same selected determinant twist. -/
theorem quaternionicSiegel_unitary_directional_transfer
    (a : Weight (p + 1)) (b : Weight (q + 1)) (ha : Antitone a) (hb : Antitone b)
    (hlow : ∃ σ : LeviCompactType B, (C).IsLeviLowest (T) σ
      (quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) (quaternionicUnitaryWeight a b)))
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation (p + 1) (q + 1)) X) (hH : H.Nondegenerate)
    (f : (Z).LeviForm) (hf : f.toForm.Nondegenerate)
    (F : UnitarySignatureContext (originalQuaternionicSiegelPair (p + 1) (q + 1)) (p + 1) (q + 1))
    (hcompact : ∀ μ hμ, (compactUnitaryFactorCoordinates (p + 1) (q + 1)).HasHighestWeight
      (F.compactType μ hμ) μ)
    (K : (Y).InvariantHermitianForm F.conjugation)
    (hform : ∀ x y : (Z).inducing.V, K.toForm x y = f.toForm x y)
    (direction : UnitaryDirection) (i : Fin (p + 1)) (j : Fin (q + 1))
    (hpos : F.PositiveOnModule (Y) K (quaternionicUnitaryWeight a b))
    (hwit : F.DirectionalWitnessOnModule (Y) K (quaternionicUnitaryWeight a b) direction i j)
    (hc : 1 < content (sites a b) (if direction = .plus then site b j else site a i)) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation (p + 1) (q + 1)) D X) :=
  quaternionicSiegel_unitary_negative_transfer p q α β hα hβ i₀ X I h23 a b ha hb hlow
    H hH f hf F hcompact K hform direction i j hpos hwit.1 hc

end ClassicalFPP.SectionFive
