import ClassicalFPP.TrivialTensorRestriction
import ClassicalFPP.PairFiniteDualRestriction

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations
open private composeRestriction from ClassicalFPP.TrivialTensorRestriction

private theorem compareAfterFactor {D E F : Type*} [Category D] [Category E] [Category F]
    (L : D ⥤ E) (L' : D ⥤ F) (R : E ⥤ F) (G : E ⥤ E) (G' H' : F ⥤ F)
    (e : L ⋙ R ≅ L') (f : G ⋙ R ≅ R ⋙ G') (i : G' ≅ H') (W : D) :
    (f ≪≫ Functor.isoWhiskerLeft R i).hom.app (L.obj W) ≫ H'.map (e.hom.app W) =
      (composeRestriction L L' R G G' e f).hom.app W ≫ i.hom.app (L'.obj W) := by
  have h : (composeRestriction L L' R G G' e f).hom.app W =
      f.hom.app (L.obj W) ≫ G'.map (e.hom.app W) := by simp [composeRestriction]
  rw [h, Category.assoc, i.hom.naturality, ← Category.assoc]
  rfl

universe u
variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (W : ModuleCat.{u} ℂ)

local instance restrictionTensorBidualFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "Tᵛ" => finiteDualModule hC T
local notation "T₀ᵛ" => finiteDualModule hB (restrictCompact r T)
local notation "G₀" => tensorRight (T₀ᵛ) hB

/-- For trivial left coefficients, the two ordinary restriction identifications agree. -/
theorem restrictCompactTrivialTensorDual :
    (restrictCompactTensorDualIso r hC hB T).hom.app (trivialCoefficients P W) ≫
        (G₀).map ((restrictCompactTrivialNatIso r hB).hom.app W) =
      (restrictCompactTrivialTensorIso r hB hC (Tᵛ)).hom.app W ≫
        tensorRightFactorMap hB (trivialCoefficients Q W)
          (restrictCompactFiniteDualIso r hC hB T).hom := by
  exact compareAfterFactor (trivialCoefficientsFunctor P) (trivialCoefficientsFunctor Q)
    (restrictCompactFunctor r) (tensorRight (Tᵛ) hC)
    (tensorRight (restrictCompact r (Tᵛ)) hB) (G₀)
    (restrictCompactTrivialNatIso r hB) (restrictCompactTensorIso r hC hB (Tᵛ))
    (tensorRightFactorIso hB (restrictCompactFiniteDualIso r hC hB T)) W

private theorem factorComposition (X : Representations.{u} Q)
    {Y U V : Representations.{u} Q} (f : Y ⟶ U) (g : U ⟶ V) :
    tensorRightFactorMap hB X f ≫ tensorRightFactorMap hB X g =
      tensorRightFactorMap hB X (f ≫ g) := by
  apply hom_ext
  apply TensorProduct.ext'
  intro x y
  rfl

private theorem factorSquare (X : Representations.{u} Q)
    {Y U V N : Representations.{u} Q} {a : Y ⟶ U} {b : U ⟶ N} {c : Y ⟶ V} {d : V ⟶ N}
    (h : a ≫ b = c ≫ d) :
    tensorRightFactorMap hB X a ≫ tensorRightFactorMap hB X b =
      tensorRightFactorMap hB X c ≫ tensorRightFactorMap hB X d := by
  rw [factorComposition, factorComposition, h]

private theorem pasting {D : Type*} [Category D] {X Y Z U V M : D}
    {p : X ⟶ Y} {f : Y ⟶ Z} {g : Z ⟶ M} {j : Y ⟶ U} {c : U ⟶ M}
    {h : X ⟶ V} {k : V ⟶ U} {a : V ⟶ M}
    (s : f ≫ g = j ≫ c) (t : p ≫ j = h ≫ k) (u : k ≫ c = a) :
    p ≫ f ≫ g = h ≫ a := by
  rw [s, ← Category.assoc, t, Category.assoc, u]

local instance restrictionTensorBidualDualFinite :
    FiniteDimensional ℂ (restrictCompact r (Tᵛ)).V :=
  inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))

set_option maxHeartbeats 475000 in
/-- The ordinary restriction square respects evaluation into the bidual, including trivial coefficients. -/
theorem restrictCompactTrivialTensorBidual :
    (restrictCompactFunctor r).map
        (tensorRightFactorMap hC (trivialCoefficients P W) (finiteDualModuleBidualIso hC T).hom) ≫
        (restrictCompactTensorDualIso r hC hB (Tᵛ)).hom.app (trivialCoefficients P W) ≫
        (tensorRight (finiteDualModule hB (restrictCompact r (Tᵛ))) hB).map
          ((restrictCompactTrivialNatIso r hB).hom.app W) =
      (restrictCompactTrivialTensorIso r hB hC T).hom.app W ≫
        tensorRightFactorMap hB (trivialCoefficients Q W)
          (finiteDualModuleBidualIso hB (restrictCompact r T)).hom ≫
        tensorRightFactorMap hB (trivialCoefficients Q W)
          (finiteDualModuleMap hB (restrictCompactFiniteDualIso r hC hB T).hom) := by
  exact pasting (restrictCompactTrivialTensorDual r hC hB (Tᵛ) W)
    (restrictCompactTrivialTensorIso_factor r hB hC T (finiteDualModuleBidualIso hC T).hom W)
    (factorSquare hB (trivialCoefficients Q W) (restrictCompactFiniteDualIso_bidual r hC hB T))

end ClassicalFPP.Representations
