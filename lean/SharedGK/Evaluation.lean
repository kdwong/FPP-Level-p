import SharedGK.Category

/-! Coordinate descriptions of objects and maps in the algebraic category. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra

namespace ClassicalFPP.GKModule

universe u
variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} (R : P.toGKCoordinates.Presentation)

theorem realizes (X : GKModule.{u} P) : IsGKModule R.pair (R.action X.coaction) X.action :=
  (P.compatible_iff_isGKModule _ _ R).mp X.compatible

/-- The object in the common algebraic category on the given space. -/
abbrev realize (X : GKModule.{u} P) : GK.{u} R.pair := ofActions (X.realizes R)

theorem realize_joint (X : GKModule.{u} P) :
    (realize R X).toJointRepresentation = X.joint R := rfl

theorem realize_hc (X : GKModule.{u} P) :
    harishChandra R.pair (realize R X) ↔ X.IsHarishChandra :=
  (GK.isHC_iff _).trans (X.isHC R).symm

/-- The intertwining linear map is unchanged by evaluation. -/
def evaluation (R : P.toGKCoordinates.Presentation) : GKModule.{u} P ⥤ GK.{u} R.pair where
  obj := realize R
  map {X Y} f :=
    let h := (intertwines_iff R X Y _).mp (morphism_intertwines f)
    (Langlands.HarishChandra.homEquiv (X.realizes R) (Y.realizes R)).symm
      (mkHom (linearMap f) h.1 h.2)
  map_id _ := GK.hom_ext rfl
  map_comp _ _ := GK.hom_ext rfl

instance : (evaluation.{u} (P := P) R).Additive where
  map_add := by intros; exact GK.hom_ext rfl

/-- The coaction of a joint action is uniquely prescribed by the rational action. -/
abbrev coordinates (R : P.toGKCoordinates.Presentation) (X : GK.{u} R.pair) : GKModule.{u} P :=
  ofJoint R X.toJointRepresentation X.isGK

theorem coordinates_action (X : GK.{u} R.pair) :
    R.action (coordinates (P := P) R X).coaction = X.compactAction :=
  (R.exists_coaction X.isGK.1).choose_spec

theorem coordinates_hc (X : GK.{u} R.pair) :
    (coordinates (P := P) R X).IsHarishChandra ↔ harishChandra R.pair X :=
  (isHC_ofJoint (P := P) R X.toJointRepresentation X.isGK).trans X.isHC_iff.symm

def writeCoordinates (R : P.toGKCoordinates.Presentation) : GK.{u} R.pair ⥤ GKModule.{u} P where
  obj := coordinates R
  map {X Y} f := ofMap (GK.linear f) ((intertwines_iff R _ _ _).mpr (by
    rw [coordinates_action, coordinates_action]
    exact ⟨GK.group f, GK.lie f⟩))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

instance : (writeCoordinates.{u} (P := P) R).Additive where
  map_add := by intros; exact hom_ext rfl

def toCoordinates (X : GKModule.{u} P) :
    X ≅ coordinates (P := P) R (realize R X) :=
  isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ((intertwines_iff R _ _ _).mpr (by
    rw [coordinates_action]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩))

def fromCoordinates (X : GK.{u} R.pair) :
    realize R (coordinates (P := P) R X) ≅ X where
  hom := GK.ofLinear LinearMap.id (by
    intro k v
    exact LinearMap.congr_fun (DFunLike.congr_fun (coordinates_action (P := P) R X) k) v)
    (fun _ _ ↦ rfl)
  inv := GK.ofLinear LinearMap.id (by
    intro k v
    exact (LinearMap.congr_fun (DFunLike.congr_fun (coordinates_action (P := P) R X) k) v).symm)
    (fun _ _ ↦ rfl)
  hom_inv_id := GK.hom_ext rfl
  inv_hom_id := GK.hom_ext rfl

/-- Evaluation in a fixed presentation preserves the vector space,
both actions and every intertwining map. -/
def presentation (R : P.toGKCoordinates.Presentation) : GKModule.{u} P ≌ GK.{u} R.pair where
  functor := evaluation R
  inverse := writeCoordinates R
  unitIso := NatIso.ofComponents (toCoordinates R) (fun _ ↦ hom_ext rfl)
  counitIso := NatIso.ofComponents (fromCoordinates (P := P) R) (fun _ ↦ GK.hom_ext rfl)
  functor_unitIso_comp _ := GK.hom_ext rfl

instance : (evaluation.{u} (P := P) R).IsEquivalence :=
  inferInstanceAs (presentation (P := P) R).functor.IsEquivalence

instance : (writeCoordinates.{u} (P := P) R).IsEquivalence :=
  inferInstanceAs (presentation (P := P) R).inverse.IsEquivalence

end ClassicalFPP.GKModule
