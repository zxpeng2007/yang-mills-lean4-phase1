import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.GaugeAction

open YangMillsMassGap

private lemma shiftSite_comm (x : Site) (μ ν : Fin 4) :
    shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ := by
  funext α
  simp [shiftSite, unitStep]
  ring

theorem gap_YM_G01 : YangMillsMassGap.Programs.GaugeAction.Stmt_PlaquetteCovariance := by
  intro N g U p
  simp only [plaquetteHolonomy, gaugeAct, mul_inv_rev, inv_inv, shiftSite_comm p.site p.dir1 p.dir2,
    mul_assoc]
  simp only [← mul_assoc, inv_mul_cancel, mul_inv_cancel, one_mul, mul_one]
