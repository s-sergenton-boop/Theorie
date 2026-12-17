import Exemples.Carre112x112.Example112x112Networks
import Interfaces.LevelPresentation
import Interfaces.LevelEnergy

/-! # Identification of the explicit networks with geometric level networks -/
open Theorie.Reseaux
namespace Theorie.Pavages.Example112x112

noncomputable def hPresentation : LevelPresentation example112x112 hNetwork where
  height v := (hHeight v : ℝ)
  bottom := 0
  top := 10
  bottom_height := by norm_num [hHeight_bottom]
  top_height := by norm_num [hHeight_top]
  tail_height i := by
    change (hHeight (hNetwork.tail i) : ℝ) =
      ((example112x112Data i).y : ℝ) + ((example112x112Data i).side : ℝ)
    exact_mod_cast hTail_data i
  head_height i := by
    change (hHeight (hNetwork.head i) : ℝ) = ((example112x112Data i).y : ℝ)
    exact_mod_cast hHead_data i
  height_injective := by
    intro v w h
    apply hHeight_injective
    change (hHeight v : ℝ) = (hHeight w : ℝ) at h
    exact_mod_cast h
  covered := hCovered

noncomputable def hLevelEquiv : Fin 11 ≃ (example112x112).Level := hPresentation.levelEquiv

theorem hLevel_card : Fintype.card (example112x112).Level = 11 := by
  simpa using (Fintype.card_congr hLevelEquiv).symm

theorem hLevel_tail (i : Fin 21) : hLevelEquiv (hNetwork.tail i) =
    (example112x112).levelNetwork.tail i := hPresentation.toLevel_tail i

theorem hLevel_head (i : Fin 21) : hLevelEquiv (hNetwork.head i) =
    (example112x112).levelNetwork.head i := hPresentation.toLevel_head i

theorem hLevel_bottom : hLevelEquiv 0 = (example112x112).bottomLevel := hPresentation.toLevel_bottom

theorem hLevel_top : hLevelEquiv 10 = (example112x112).topLevel := hPresentation.toLevel_top

theorem hLevel_energy : hNetwork.energy (fun v => (hHeight v : ℝ)) = 12544 := by
  change hNetwork.energy hPresentation.height = _
  rw [hPresentation.energy_eq, Tiling.levelNetwork_energy_eq_height_mul_width]
  norm_num

noncomputable def vPresentation : LevelPresentation example112x112.transpose vNetwork where
  height v := (vHeight v : ℝ)
  bottom := 0
  top := 12
  bottom_height := by norm_num [vHeight_bottom]
  top_height := by norm_num [vHeight_top]
  tail_height i := by
    change (vHeight (vNetwork.tail i) : ℝ) =
      ((example112x112Data i).x : ℝ) + ((example112x112Data i).side : ℝ)
    exact_mod_cast vTail_data i
  head_height i := by
    change (vHeight (vNetwork.head i) : ℝ) = ((example112x112Data i).x : ℝ)
    exact_mod_cast vHead_data i
  height_injective := by
    intro v w h
    apply vHeight_injective
    change (vHeight v : ℝ) = (vHeight w : ℝ) at h
    exact_mod_cast h
  covered := vCovered

noncomputable def vLevelEquiv : Fin 13 ≃ (example112x112.transpose).Level := vPresentation.levelEquiv

theorem vLevel_card : Fintype.card (example112x112.transpose).Level = 13 := by
  simpa using (Fintype.card_congr vLevelEquiv).symm

theorem vLevel_tail (i : Fin 21) : vLevelEquiv (vNetwork.tail i) =
    (example112x112.transpose).levelNetwork.tail i := vPresentation.toLevel_tail i

theorem vLevel_head (i : Fin 21) : vLevelEquiv (vNetwork.head i) =
    (example112x112.transpose).levelNetwork.head i := vPresentation.toLevel_head i

theorem vLevel_bottom : vLevelEquiv 0 = (example112x112.transpose).bottomLevel := vPresentation.toLevel_bottom

theorem vLevel_top : vLevelEquiv 12 = (example112x112.transpose).topLevel := vPresentation.toLevel_top

theorem vLevel_energy : vNetwork.energy (fun v => (vHeight v : ℝ)) = 12544 := by
  change vNetwork.energy vPresentation.height = _
  rw [vPresentation.energy_eq, Tiling.levelNetwork_energy_eq_height_mul_width]
  norm_num

#print axioms Theorie.Pavages.Example112x112.hPresentation
#print axioms Theorie.Pavages.Example112x112.hLevelEquiv
#print axioms Theorie.Pavages.Example112x112.hLevel_card
#print axioms Theorie.Pavages.Example112x112.hLevel_tail
#print axioms Theorie.Pavages.Example112x112.hLevel_head
#print axioms Theorie.Pavages.Example112x112.hLevel_bottom
#print axioms Theorie.Pavages.Example112x112.hLevel_top
#print axioms Theorie.Pavages.Example112x112.hLevel_energy
#print axioms Theorie.Pavages.Example112x112.vPresentation
#print axioms Theorie.Pavages.Example112x112.vLevelEquiv
#print axioms Theorie.Pavages.Example112x112.vLevel_card
#print axioms Theorie.Pavages.Example112x112.vLevel_tail
#print axioms Theorie.Pavages.Example112x112.vLevel_head
#print axioms Theorie.Pavages.Example112x112.vLevel_bottom
#print axioms Theorie.Pavages.Example112x112.vLevel_top
#print axioms Theorie.Pavages.Example112x112.vLevel_energy

end Theorie.Pavages.Example112x112
