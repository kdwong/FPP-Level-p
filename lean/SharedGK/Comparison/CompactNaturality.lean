import SharedGK.Modules.Basic
import SharedGK.BottomLayer.BottomLayerSquare
import SharedGK.Comparison.DerivedEvaluation

/-! Naturality of the derived comparison in the compact and ambient coefficients. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

private theorem evaluateCompactSquare {C D E F : Type*}
    [Category C] [Category D] [Category E] [Category F]
    {L K : C ⥤ D} {A : E ⥤ F} {H : F ⥤ D} {B : E ⥤ C}
    (α : L ≅ K) (β : A ⋙ H ≅ B ⋙ K)
    {M M' U : C} {Z Z' : E} {X : D} {V : F}
    (μ : X ≅ L.obj M') (e : M' ⟶ B.obj Z)
    (g : X ⟶ H.obj V) (a : V ⟶ A.obj Z)
    (h : μ.hom ≫ α.hom.app M' ≫ K.map e = g ≫ H.map a ≫ β.hom.app Z)
    (f : U ⟶ M) (i : M ⟶ M') (d : Z ⟶ Z') :
    K.map (f ≫ i ≫ e ≫ B.map d) ≫ β.inv.app Z' =
      (K.map f ≫ α.inv.app M) ≫ (L.map i ≫ μ.inv) ≫
        (g ≫ H.map a) ≫ H.map (A.map d) :=
  bottomLayerSquare (E := 𝟭 D) (F := 𝟭 C) (L := L) (K := K) (A := A) (H := H) (B := B)
    α β μ.symm e (g ≫ H.map a) (by rw [Category.assoc]; exact h) f i d

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

set_option quotPrecheck false
local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree

local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "r" => compactMap Q ha hb
local notation "h" => compactStable C

local notation "b" => compactAtLevi C
local notation "s" => HarishChandraPair.CompactMap.subpair (compactMap Q ha hb) h b

open Representations

local notation "P₀" => P.compactLiePair C.ambientPoints
local notation "Q₀" => Q.compactLieAtLeviGroup C.ambientPoints
local notation "U" => compactAtLeviPresentation C
local notation "c" => Q.restriction.toCoalgHom.toLinearMap
local notation "dP" => P.compactLiePair_preservesBracket C.ambientPoints
local notation "dQ" => Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints
local notation "iP" => P.compactLiePair_inclusion C.ambientPoints
local notation "iQ" => Q.compactLieAtLeviGroup_inclusion C.ambientPoints
local notation "aP" => P.compactLiePair_adjoint C.ambientPoints
local notation "aQ" => Q.compactLieAtLeviGroup_adjoint C.ambientPoints
local notation "K₁" => restrictLieFunctor P.k.incl iP aP
local notation "K₂" => restrictLieFunctor P.k.incl iQ aQ
local notation "ξ" => lieRestrictionIso (G := P.pairCoordinates) P₀ iP aP
local notation "χ" => lieRestrictionIso (G := Q.ambientPair) Q₀ iQ aQ

set_option Elab.async false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 60000
variable (n : ℕ)
local notation "Γ₀" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket c n
local notation "Γ₁" => zuckermanDerived dP dQ c n
local notation "Γ₂" => HarishChandraPair.CompactMap.rightZuckerman r n
local notation "Γ₃" => HarishChandraPair.CompactMap.rightZuckerman s n
local notation "δ" => Q.zuckermanDerived_compactLieIso C.ambientPoints C.leviPoints n
local notation "ζ" => zuckermanIdentity Q ha hb n
local notation "j" => HarishChandraPair.CompactMap.changeRightZuckerman r h b n

theorem compactNaturality (X : GK.{0} (restricted Q C.levi_isLinearlyReductive))
    {M Y : GK.{0} (b).pair} {Z : GK.{0} (restricted Q hb)} :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    ∀ (f : Y ⟶ M) (i : M ⟶ (K₂).obj X) (d : X ⟶ Z),
      (Γ₃).map (f ≫ i ≫ (χ).hom.app X ≫ (b).restrict.map d) ≫ (j).inv.app Z =
        ((Γ₃).map f ≫ (compactEvaluation C n).inv.app M) ≫
          ((Γ₁).map i ≫ (δ).inv.app X) ≫
          ((ξ).hom.app ((Γ₀).obj X) ≫ (h).restrict.map ((ζ).hom.app X)) ≫
          (h).restrict.map ((Γ₂).map d) :=
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  fun f i d ↦ evaluateCompactSquare («H» := (h).restrict) (B := (b).restrict)
    («L» := Γ₁) (K := Γ₃) («A» := Γ₂) (compactEvaluation C n) j
    (M := M) (M' := (K₂).obj X) («U» := Y) (Z := X) (Z' := Z)
    (X := (K₁).obj ((Γ₀).obj X)) (V := (Γ₀).obj X)
    ((δ).app X) ((χ).hom.app X) ((ξ).hom.app ((Γ₀).obj X)) ((ζ).hom.app X)
    (compactEvaluation_derived_square C X n) f i d

end ClassicalFPP.ABPTV
