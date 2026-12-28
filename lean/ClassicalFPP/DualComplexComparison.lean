import ClassicalFPP.HomologyExactComparison

noncomputable section

open CategoryTheory Opposite

namespace ClassicalFPP.HomologyComparison

variable {C A D B : Type*} [Category* C] [Preadditive C] [Category* A] [Preadditive A]
  [Category* D] [Preadditive D] [Category* B] [Preadditive B]
  (F : C ⥤ A) (G : D ⥤ B) (H : Aᵒᵖ ⥤ B) (L : Cᵒᵖ ⥤ D)
  [F.Additive] [G.Additive] [H.Additive] [L.Additive]

local notation "up" => ComplexShape.up ℕ
local notation "down" => ComplexShape.down ℕ

/-- Evaluate a comparison from the dual of an induced object to induction of
the dual termwise, with both composites written on the indicated complexes. -/
def dualComparisonOnComplex (δ : F.op ⋙ H ≅ L ⋙ G) (J : ChainComplex C ℕ) :
    (H.mapHomologicalComplex (up)).obj (((F.mapHomologicalComplex (down)).obj J).op) ⟶
      (G.mapHomologicalComplex (up)).obj ((L.mapHomologicalComplex (up)).obj J.op) :=
  (NatIso.mapHomologicalComplex δ (up)).hom.app J.op

/-- Termwise comparison from restriction of the dual to the dual of the
restricted complex. -/
def dualRestrictionOnComplex (e : L ⋙ G ≅ F.op ⋙ H) (J : ChainComplex C ℕ) :
    (G.mapHomologicalComplex (up)).obj ((L.mapHomologicalComplex (up)).obj J.op) ⟶
      (H.mapHomologicalComplex (up)).obj (((F.mapHomologicalComplex (down)).obj J).op) :=
  (Functor.mapHomologicalComplexCompIso e (up)).hom.app J.op

theorem dualComparisonOnComplex_f (δ : F.op ⋙ H ≅ L ⋙ G) (J : ChainComplex C ℕ) (i : ℕ) :
    (dualComparisonOnComplex F G H L δ J).f i = δ.hom.app (op (J.X i)) := rfl

theorem dualRestrictionOnComplex_f (e : L ⋙ G ≅ F.op ⋙ H) (J : ChainComplex C ℕ) (i : ℕ) :
    (dualRestrictionOnComplex F G H L e J).f i = e.hom.app (op (J.X i)) := rfl

end ClassicalFPP.HomologyComparison
