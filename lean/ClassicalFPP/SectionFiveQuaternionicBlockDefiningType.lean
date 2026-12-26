import ClassicalFPP.SectionFiveMinusculeDefiningCyclic
import ClassicalFPP.SectionFiveQuaternionicBlockHighestConstituent

/-! The original block defining representation is an actual compact type. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

section Differential
variable (r : ℕ)
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r
local notation "g" => LieAlgebra.Symplectic.sp (Fin r) ℂ
local notation "E" => (Fin r ⊕ Fin r → ℂ)
local notation "F" => (Fin (r + r) → ℂ)
private local instance : TauCeti.Comodule ℂ B E := quaternionicCompactBlockDefining r
private local instance : TauCeti.Comodule ℂ B F := quaternionicCompactDefiningRepresentation r
private local instance : LieRingModule g E := LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance : LieModule ℂ g E := LieModule.compLieHom E minusculeDefiningLieHom
private local instance : LieRingModule g F := LieRingModule.compLieHom F (originalDefiningSymplecticLieHom r)
private local instance : LieModule ℂ g F := LieModule.compLieHom F (originalDefiningSymplecticLieHom r)

/-- The original rational block defining differential is the standard symplectic action. -/
theorem quaternionicCompactBlockDefining_symplecticAction
    (D : AlgebraicGroupLieAlgebra ℂ B) (w : E) :
    lieAction E D w = ⁅quaternionicCompactDefiningLieEquiv r D, w⁆ := by
  let e := (originalDefiningBlockLieEquiv r).symm
  let F₀ : Hom ℂ B E F := transportHom (quaternionicCompactDefiningRepresentation r) e.toLinearEquiv
  apply e.injective
  have hd := differential_natural D F₀ w
  have ha : lieAction F D (e w) = ⁅quaternionicCompactDefiningLieEquiv r D, e w⁆ := by
    change lieAction F D (e w) = originalDefiningSymplecticLieHom r
      (quaternionicCompactDefiningLieEquiv r D) (e w)
    change lieAction F D (e w) = lieAction F ((quaternionicCompactDefiningLieEquiv r).symm
      (quaternionicCompactDefiningLieEquiv r D)) (e w)
    rw [LieEquiv.symm_apply_apply]
  exact hd.symm.trans (ha.trans (e.map_lie _ w).symm)
end Differential

section CompactType
variable (n : ℕ)
local notation "s" => n + 1
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra s
local notation "g" => LieAlgebra.Symplectic.sp (Fin s) ℂ
local notation "h" => minusculeCartan (I := Fin s)
local notation "E" => (Fin s ⊕ Fin s → ℂ)
private local instance : TauCeti.Comodule ℂ B E := quaternionicCompactBlockDefining s
private local instance : LieRingModule g E := LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance : LieModule ℂ g E := LieModule.compLieHom E minusculeDefiningLieHom

/-- The actual block defining representation is rationally isomorphic to a
compact type of the first-box highest weight in every positive rank. -/
theorem quaternionicCompactBlockDefining_exists_compactType :
    ∃ ρ : CompactType (quaternionicCompactCoordinateAlgebra s),
      OriginalCompactTypeHighest n ρ (minusculeSignedWeight (I := Fin s) (.inl 0)) ∧
      (letI := ρ.action
       ∃ F : Hom ℂ B (Fin ρ.dim → ℂ) E, Function.Bijective F.toLinearMap) := by
  let t : E := Pi.single (.inl 0) 1
  have ht := minusculeDefining_first_highest n
  let N := LieSubmodule.lieSpan ℂ g {t}
  let S : TauCeti.Subcomodule ℂ B E := ⊤
  have hcarrier : S.toSubmodule = N.toSubmodule := by
    have hn : N = ⊤ := minusculeDefining_lieSpan_basis_eq_top (0 : Fin s)
    rw [hn]
    rfl
  have hs := simple_subcomodule_of_equiv_irreducible_carrier
    (quaternionicCompactDefiningLieEquiv s) (quaternionicCompactBlockDefining_symplecticAction s)
    N S hcarrier (isIrreducible_lieSpan_symplectic_highest _ t ht)
  letI : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
  letI : Module.Flat ℂ B := Module.Flat.of_free
  letI := S.instComodule
  obtain ⟨ρ, e, he⟩ := exists_compactType_equiv_of_simple
    (A₀ := quaternionicCompactCoordinateAlgebra s) (W := S) S.instComodule hs
  letI := ρ.action
  let F : Hom ℂ B (Fin ρ.dim → ℂ) E := S.subtype.comp ⟨e.toLinearMap, he⟩
  have hF : Function.Injective F.toLinearMap := fun _ _ hxy ↦ e.injective (Subtype.ext hxy)
  have hsurj : Function.Surjective F.toLinearMap := by
    intro v
    refine ⟨e.symm ⟨v, trivial⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨v, trivial⟩)
  let w : Fin ρ.dim → ℂ := e.symm ⟨t, trivial⟩
  have hfw : F w = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, trivial⟩)
  letI : LieRingModule g (Fin ρ.dim → ℂ) := LieRingModule.compLieHom _
    ((lieAction (Fin ρ.dim → ℂ)).comp (quaternionicCompactDefiningLieEquiv s).symm.toLieHom)
  letI : LieModule ℂ g (Fin ρ.dim → ℂ) := LieModule.compLieHom _
    ((lieAction (Fin ρ.dim → ℂ)).comp (quaternionicCompactDefiningLieEquiv s).symm.toLieHom)
  let G : (Fin ρ.dim → ℂ) →ₗ⁅ℂ,g⁆ E :=
    { F.toLinearMap with
      map_lie' := fun {X u} ↦ by
        have hd := differential_natural ((quaternionicCompactDefiningLieEquiv s).symm X) F u
        have ha := quaternionicCompactBlockDefining_symplecticAction s
          ((quaternionicCompactDefiningLieEquiv s).symm X) (F u)
        have ha' : lieAction E ((quaternionicCompactDefiningLieEquiv s).symm X) (F u) = ⁅X, F u⁆ := by
          simpa only [LieEquiv.apply_symm_apply] using ha
        exact hd.symm.trans ha' }
  have htw : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeSignedWeight (I := Fin s) (.inl 0)) (G w) := by
    change IsHighestWeightVector _ _ _ (F w)
    rw [hfw]
    exact ht
  exact ⟨ρ, ⟨w, highestWeightVector_of_injective_lieHom h (minusculePositiveAlgebra n)
    _ G hF w htw⟩, F, hF, hsurj⟩
end CompactType
end ClassicalFPP.SectionFive
