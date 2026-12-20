import ClassicalFPP.ZuckermanDerived

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

open PairModule

local notation "N" => Q.normalizedParabolic
private abbrev leviModules := PairModule.{u} Q.leviPair
private abbrev coinducedObject (Z : Q.leviModules) := Q.normalizedCoinduced.{u, u, u} Z
local notation "C" => coinducedObject Q
local notation "Levi" => leviModules Q

/-- Determinant twisting and inflation preserve maps of Levi modules. -/
def normalizedParabolicMap {Z W : Levi} (f : Z ⟶ W) : N Z ⟶ N W := by
  let F := linearMap f
  refine ofMap F ⟨?_, ?_⟩
  · intro x v
    change Z.V at v
    change F (Q.leviDeterminantTwist Z.action (Q.projection x) v) =
      Q.leviDeterminantTwist W.action (Q.projection x) (F v)
    have h : F (Z.action (Q.projection x) v) = W.action (Q.projection x) (F v) :=
      (morphism_intertwines f).1 (Q.projection x) v
    rw [Q.leviDeterminantTwist_apply, Q.leviDeterminantTwist_apply, map_add, map_smul, h]
  · let s := RationalComodule.shift Z.V Q.determinantCharacter
    let t := RationalComodule.shift W.V Q.determinantCharacter
    change (t.comp W.coact).comp F = (F.rTensor B).comp (s.comp Z.coact)
    rw [LinearMap.comp_assoc, show W.coact.comp F = (F.rTensor B).comp Z.coact from
      (morphism_intertwines f).2, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
    congr 1
    change (TensorProduct.map LinearMap.id _).comp (TensorProduct.map F LinearMap.id) =
      (TensorProduct.map F LinearMap.id).comp (TensorProduct.map LinearMap.id _)
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]

/-- Evaluation at the enveloping unit for normalized parabolic coinduction. -/
abbrev normalizedCoinductionCounit (Z : Levi) : (C Z).V →ₗ[ℂ] Z.V :=
  RationalAdjunction.counit (N Z) Q.ambient_preservesBracket
    (EnvelopingCoinduction.action Q.q (N Z).action)
    (EnvelopingCoinduction.counit Q.q (N Z).action) LinearMap.id

local notation "ε" => Q.normalizedCoinductionCounit

theorem normalizedCoinductionCounit_intertwines (Z : Levi) :
    IntertwinesRestriction Q.q.incl LinearMap.id (C Z) (N Z) (ε Z) :=
  RationalAdjunction.counit_intertwines (N Z) Q.ambient_preservesBracket _ _ _ Q.q.incl
    (EnvelopingCoinduction.counit_intertwines Q.q (N Z).action)

/-- The adjunction determines a unique morphism with a prescribed counit. -/
theorem normalizedCoinduction_lift (Z : Levi) (Y : PairModule.{u} Q.ambientPair)
    (f : Y.V →ₗ[ℂ] (N Z).V) (hf : IntertwinesRestriction Q.q.incl LinearMap.id Y (N Z) f) :
    ∃! F : Y.V →ₗ[ℂ] (C Z).V, Y.Intertwines (C Z) F ∧ (ε Z).comp F = f := by
  apply RationalAdjunction.existsUnique_lift (N Z) Q.ambient_preservesBracket _ _ _ Q.q.incl Y f hf
  refine ⟨EnvelopingCoinduction.lift Q.q (N Z).action Y.action f hf.1, ⟨?_, ?_⟩, ?_⟩
  · exact EnvelopingCoinduction.lift_intertwines Q.q (N Z).action Y.action f hf.1
  · exact LinearMap.ext (EnvelopingCoinduction.counit_lift Q.q (N Z).action Y.action f hf.1)
  · intro F hF
    exact EnvelopingCoinduction.lift_unique Q.q (N Z).action Y.action f hf.1 hF.1
      (LinearMap.congr_fun hF.2)

private theorem normalizedCounit_comp_intertwines {Z W : Levi} (f : Z ⟶ W) :
    IntertwinesRestriction Q.q.incl LinearMap.id (C Z) (N W)
      ((linearMap (Q.normalizedParabolicMap f)).comp (ε Z)) := by
  let h := Q.normalizedCoinductionCounit_intertwines Z
  let g := linearMap (Q.normalizedParabolicMap f)
  let hg := morphism_intertwines (Q.normalizedParabolicMap f)
  refine ⟨fun x v ↦ (congrArg g (h.1 x v)).trans (hg.1 x ((ε Z) v)), ?_⟩
  change (N W).coact.comp (g.comp (ε Z)) =
    (TensorProduct.map (g.comp (ε Z)) LinearMap.id).comp (C Z).coact
  rw [← LinearMap.comp_assoc, hg.2, LinearMap.comp_assoc, h.2,
    ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

private def normalizedCoinducedMap {Z W : Levi} (f : Z ⟶ W) : C Z ⟶ C W :=
  let h := (Q.normalizedCoinduction_lift W (C Z) _ (Q.normalizedCounit_comp_intertwines f)).exists
  ofMap h.choose h.choose_spec.1

private theorem normalizedCoinducedMap_counit {Z W : Levi} (f : Z ⟶ W) :
    (ε W).comp (linearMap (Q.normalizedCoinducedMap f)) = (linearMap f).comp (ε Z) :=
  let h := (Q.normalizedCoinduction_lift W (C Z) _ (Q.normalizedCounit_comp_intertwines f)).exists
  h.choose_spec.2

private theorem normalizedCoinducedMap_ext {Z : Levi} {Y : PairModule.{u} Q.ambientPair}
    {f g : Y ⟶ C Z} (h : (ε Z).comp (linearMap f) = (ε Z).comp (linearMap g))
    (hf : IntertwinesRestriction Q.q.incl LinearMap.id Y (N Z) ((ε Z).comp (linearMap f))) :
    f = g := by
  obtain ⟨H, _, hu⟩ := Q.normalizedCoinduction_lift Z Y _ hf
  exact hom_ext ((hu _ ⟨morphism_intertwines f, rfl⟩).trans
    (hu _ ⟨morphism_intertwines g, h.symm⟩).symm)

/-- Normalized parabolic coinduction on Levi modules and their maps. -/
def normalizedCoinductionFunctor : Levi ⥤ PairModule.{u} Q.ambientPair where
  obj := C
  map f := Q.normalizedCoinducedMap f
  map_id Z := by
    apply Q.normalizedCoinducedMap_ext
    · rw [normalizedCoinducedMap_counit, linearMap_id, LinearMap.id_comp] <;> rfl
    · rw [normalizedCoinducedMap_counit, linearMap_id, LinearMap.id_comp]
      exact Q.normalizedCoinductionCounit_intertwines Z
  map_comp f g := by
    apply Q.normalizedCoinducedMap_ext
    · apply LinearMap.ext
      intro x
      have h {T U : Levi} (k : T ⟶ U) (y : (C T).V) :
          (ε U) (linearMap (Q.normalizedCoinducedMap k) y) = linearMap k ((ε T) y) :=
        LinearMap.congr_fun (Q.normalizedCoinducedMap_counit k) y
      simp only [LinearMap.comp_apply, linearMap_comp, h]
    · exact Q.normalizedCoinducedMap_counit (f ≫ g) ▸ Q.normalizedCounit_comp_intertwines (f ≫ g)

instance normalizedCoinductionFunctor_additive : (Q.normalizedCoinductionFunctor).Additive where
  map_add := by
    intro Z W f g
    change Q.normalizedCoinducedMap (f + g) = Q.normalizedCoinducedMap f + Q.normalizedCoinducedMap g
    apply Q.normalizedCoinducedMap_ext
    · simp only [normalizedCoinducedMap_counit, linearMap_add, LinearMap.add_comp, LinearMap.comp_add]
    · exact Q.normalizedCoinducedMap_counit (f + g) ▸ Q.normalizedCounit_comp_intertwines (f + g)

/-- Evaluation at the unit commutes with the canonical map of normalized coinductions. -/
theorem normalizedCoinductionFunctor_counit {Z W : Levi} (f : Z ⟶ W) :
    (ε W).comp (linearMap ((Q.normalizedCoinductionFunctor).map f)) =
      (linearMap f).comp (ε Z) :=
  Q.normalizedCoinducedMap_counit f

/-- A morphism into normalized coinduction is determined by its counit. -/
theorem normalizedCoinduction_hom_ext {Z : Levi} {Y : PairModule.{u} Q.ambientPair}
    {f g : Y ⟶ C Z} (hfg : (ε Z).comp (linearMap f) = (ε Z).comp (linearMap g)) :
    f = g := by
  let e : (C Z).V →ₗ[ℂ] (N Z).V := ε Z
  let k := linearMap f
  have he := Q.normalizedCoinductionCounit_intertwines Z
  have hk := morphism_intertwines f
  apply Q.normalizedCoinducedMap_ext hfg
  refine ⟨fun x y ↦ (congrArg e (hk.1 (x : ℂ ⊗[ℝ] g₀) y)).trans (he.1 x (k y)), ?_⟩
  change (N Z).coact.comp (e.comp k) = (TensorProduct.map (e.comp k) LinearMap.id).comp Y.coact
  have he' : (N Z).coact.comp e = (TensorProduct.map e LinearMap.id).comp (C Z).coact := he.2
  have hk' : (C Z).coact.comp k = (TensorProduct.map k LinearMap.id).comp Y.coact := hk.2
  rw [← LinearMap.comp_assoc, he', LinearMap.comp_assoc, hk',
    ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

/-- The normalized right cohomological induction functor in degree $n$. -/
def rightCohomologicalInductionFunctor (n : ℕ) : Levi ⥤ PairModule.{u} P.algebraicPair :=
  Q.normalizedCoinductionFunctor ⋙ zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap n

@[simp] theorem rightCohomologicalInductionFunctor_obj (n : ℕ) (Z : Levi) :
    (Q.rightCohomologicalInductionFunctor n).obj Z = Q.rightCohomologicalInduction n Z := rfl

end ClassicalFPP.ProperThetaStableParabolic
