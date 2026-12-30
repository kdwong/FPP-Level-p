import AlgebraicFPP.Symplectic.QuaternionicContentCoefficient
import AlgebraicFPP.Symplectic.FibreSymmetry
import AlgebraicFPP.Symplectic.RestoredSymmetry
import AlgebraicFPP.Symplectic.QuaternionicSymmetricRows
import AlgebraicFPP.Symplectic.RowInvolution

/-! Intrinsic symmetry and uniqueness of the quaternionic fine Cartan. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q
local notation "D" => realization α β hα hβ i₀
local notation "C" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "W" => Rows.compactWeight α β
open Langlands.HarishChandra
variable {X : HC.{0} (quaternionicSymplecticPresentation p q).pair}
  {lam : Dual ℂ (originalQuaternionicCompactCartan p q)}
  (Z : ABPTV.CorrespondingLeviDatum
    (quaternionicContentBottomLayerCartan α β hα hβ i₀) X
    (originalQuaternionicRowWeight p q α β) lam)

theorem block_symmetry (x : ℝ) (n : ℕ) [Nonempty (Fin n)]
    (e : Fin n ≃ {i // (c) i = x}) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      (b).repr Z.parameter (e (σ i)).val =
        2 * (Rows.centre α β x : ℂ) - (b).repr Z.parameter (e i).val := by
  obtain ⟨v,r,hn,hd,ho⟩ := coefficient α β hα hβ i₀ Z
  obtain ⟨R,t,ht,hw⟩ := Rows.choose (α := α) (β := β) (x := x) e hα hβ
  exact (D).symmetric («Q» := Q) e (diagonal α β hα hβ i₀) Z.inducing Z.parameter
    Z.character v r hn (a) (matrix_unit α β hα hβ i₀) Rows.side (W) hd ho
    (Rows.centre α β x) R t ht hw

theorem symmetric :
    SymmetricDifferences (c)
      (fun i ↦ ((b).repr (Z.parameter + (Q).rhoU) i).re - (c) i) := by
  have h := SymmetricDifferences.restored (c) (fun i ↦ (b).repr Z.parameter i)
    (fun i ↦ (b).repr (Q).rhoU i) (Rows.centre α β) (centre_eq α β hα hβ i₀)
    (block_symmetry α β hα hβ i₀ Z)
  simpa only [map_add,Finsupp.add_apply] using h

/-- For the actual lowest-type correspondent at the content grading,
the restored parameter determines the two compact rows and the
opposite pairs of split deviations, with all multiplicities. -/
theorem fine_cartan :
    ∃! f : CartanData, f.Rows (c) ∧
      f.Spectrum (c) (fun i ↦ ((b).repr (Z.parameter + (Q).rhoU) i).re) :=
  (CartanData.existsUnique_at_contents hα hβ _).mpr (symmetric α β hα hβ i₀ Z)

end ClassicalFPP.SectionFive.Contents
