import Exemples.Rectangle32x33.Example32x33Networks
import Interfaces.LevelPresentation
import Interfaces.LevelEnergy

/-! # Identification of the explicit networks with geometric level networks -/
open Theorie.Reseaux
namespace Theorie.Pavages.Example32x33

noncomputable def hPresentation : LevelPresentation example32x33 hNetwork where
  height v := (hHeight v : ℝ)
  bottom := 0
  top := 5
  bottom_height := by norm_num [hHeight_bottom]
  top_height := by norm_num [hHeight_top]
  tail_height i := by
    change (hHeight (hNetwork.tail i) : ℝ) =
      ((example32x33Data i).y : ℝ) + ((example32x33Data i).side : ℝ)
    exact_mod_cast hTail_data i
  head_height i := by
    change (hHeight (hNetwork.head i) : ℝ) = ((example32x33Data i).y : ℝ)
    exact_mod_cast hHead_data i
  height_injective := by
    intro v w h
    apply hHeight_injective
    change (hHeight v : ℝ) = (hHeight w : ℝ) at h
    exact_mod_cast h
  covered := hCovered

noncomputable def hLevelEquiv : Fin 6 ≃ (example32x33).Level := hPresentation.levelEquiv

theorem hLevel_card : Fintype.card (example32x33).Level = 6 := by
  simpa using (Fintype.card_congr hLevelEquiv).symm

theorem hLevel_tail (i : Fin 9) : hLevelEquiv (hNetwork.tail i) =
    (example32x33).levelNetwork.tail i := hPresentation.toLevel_tail i

theorem hLevel_head (i : Fin 9) : hLevelEquiv (hNetwork.head i) =
    (example32x33).levelNetwork.head i := hPresentation.toLevel_head i

theorem hLevel_bottom : hLevelEquiv 0 = (example32x33).bottomLevel := hPresentation.toLevel_bottom

theorem hLevel_top : hLevelEquiv 5 = (example32x33).topLevel := hPresentation.toLevel_top

theorem hLevel_energy : hNetwork.energy (fun v => (hHeight v : ℝ)) = 1056 := by
  change hNetwork.energy hPresentation.height = _
  rw [hPresentation.energy_eq, Tiling.levelNetwork_energy_eq_height_mul_width]
  norm_num

noncomputable def vPresentation : LevelPresentation example32x33.transpose vNetwork where
  height v := (vHeight v : ℝ)
  bottom := 0
  top := 5
  bottom_height := by norm_num [vHeight_bottom]
  top_height := by norm_num [vHeight_top]
  tail_height i := by
    change (vHeight (vNetwork.tail i) : ℝ) =
      ((example32x33Data i).x : ℝ) + ((example32x33Data i).side : ℝ)
    exact_mod_cast vTail_data i
  head_height i := by
    change (vHeight (vNetwork.head i) : ℝ) = ((example32x33Data i).x : ℝ)
    exact_mod_cast vHead_data i
  height_injective := by
    intro v w h
    apply vHeight_injective
    change (vHeight v : ℝ) = (vHeight w : ℝ) at h
    exact_mod_cast h
  covered := vCovered

noncomputable def vLevelEquiv : Fin 6 ≃ (example32x33.transpose).Level := vPresentation.levelEquiv

theorem vLevel_card : Fintype.card (example32x33.transpose).Level = 6 := by
  simpa using (Fintype.card_congr vLevelEquiv).symm

theorem vLevel_tail (i : Fin 9) : vLevelEquiv (vNetwork.tail i) =
    (example32x33.transpose).levelNetwork.tail i := vPresentation.toLevel_tail i

theorem vLevel_head (i : Fin 9) : vLevelEquiv (vNetwork.head i) =
    (example32x33.transpose).levelNetwork.head i := vPresentation.toLevel_head i

theorem vLevel_bottom : vLevelEquiv 0 = (example32x33.transpose).bottomLevel := vPresentation.toLevel_bottom

theorem vLevel_top : vLevelEquiv 5 = (example32x33.transpose).topLevel := vPresentation.toLevel_top

theorem vLevel_energy : vNetwork.energy (fun v => (vHeight v : ℝ)) = 1056 := by
  change vNetwork.energy vPresentation.height = _
  rw [vPresentation.energy_eq, Tiling.levelNetwork_energy_eq_height_mul_width]
  norm_num

#print axioms Theorie.Pavages.Example32x33.hPresentation
#print axioms Theorie.Pavages.Example32x33.hLevelEquiv
#print axioms Theorie.Pavages.Example32x33.hLevel_card
#print axioms Theorie.Pavages.Example32x33.hLevel_tail
#print axioms Theorie.Pavages.Example32x33.hLevel_head
#print axioms Theorie.Pavages.Example32x33.hLevel_bottom
#print axioms Theorie.Pavages.Example32x33.hLevel_top
#print axioms Theorie.Pavages.Example32x33.hLevel_energy
#print axioms Theorie.Pavages.Example32x33.vPresentation
#print axioms Theorie.Pavages.Example32x33.vLevelEquiv
#print axioms Theorie.Pavages.Example32x33.vLevel_card
#print axioms Theorie.Pavages.Example32x33.vLevel_tail
#print axioms Theorie.Pavages.Example32x33.vLevel_head
#print axioms Theorie.Pavages.Example32x33.vLevel_bottom
#print axioms Theorie.Pavages.Example32x33.vLevel_top
#print axioms Theorie.Pavages.Example32x33.vLevel_energy

end Theorie.Pavages.Example32x33
