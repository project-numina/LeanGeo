import LeanGeo.Theorem.Quadrilateral.Basic

/-!
# Varignon's midpoint-parallelism theorem

This module formalizes the four triangle-midsegment consequences associated
with Varignon's theorem.  For a quadrilateral split by its diagonals, each
side joining consecutive side-midpoints is parallel to the corresponding
diagonal: EF and GH are parallel to AC, while FG and HE are parallel to BD.

The parallel relation is represented in LeanGeo by non-intersection of lines.
-/

set_option maxHeartbeats 0

namespace LeanGeo

/-- Reversing the endpoints of a segment does not change its midpoint. -/
theorem midpoint_symm :
    ∀ (A M B : Point), MidPoint A M B → MidPoint B M A := by
  euclid_intros
  constructor
  · have h_between : between A M B := by
      euclid_finish
    exact (between_symm A M B h_between).1
  · euclid_finish

/--
Varignon's four midsegment-parallelism statements.

The hypotheses describe the four triangles obtained by splitting the
quadrilateral ABCD along AC and BD, the four side-midpoint relations, and
the four lines through consecutive midpoints.

The conclusion states that EF and GH do not intersect AC, and FG and HE
do not intersect BD.  Thus each midpoint side is parallel to the relevant
diagonal, by LeanGeo's non-intersection representation of parallelism.
-/
theorem varignon_midsegments_parallel_to_diagonals
    (A B C D E F G H : Point)
    (AB BC CD DA EF FG GH HE AC BD : Line)
    (hBAC : formTriangle B A C AB AC BC)
    (hDCA : formTriangle D C A CD AC DA)
    (hCBD : formTriangle C B D BC BD CD)
    (hADB : formTriangle A D B DA BD AB)
    (hEF : distinctPointsOnLine E F EF)
    (hFG : distinctPointsOnLine F G FG)
    (hGH : distinctPointsOnLine G H GH)
    (hHE : distinctPointsOnLine H E HE)
    (hAEB : MidPoint A E B)
    (hBFC : MidPoint B F C)
    (hCGD : MidPoint C G D)
    (hDHA : MidPoint D H A) :
    (¬ AC.intersectsLine EF) ∧
    (¬ AC.intersectsLine GH) ∧
    (¬ BD.intersectsLine FG) ∧
    (¬ BD.intersectsLine HE) := by
  have hBEA : MidPoint B E A := midpoint_symm A E B hAEB
  have hCFB : MidPoint C F B := midpoint_symm B F C hBFC
  have hDGC : MidPoint D G C := midpoint_symm C G D hCGD
  have hAHD : MidPoint A H D := midpoint_symm D H A hDHA

  have hEF_AC : ¬ AC.intersectsLine EF :=
    triangleMidsegment_parallel_base B A C E F AB AC BC EF
      ⟨hBAC, hEF, hBEA, hBFC⟩

  have hGH_AC : ¬ AC.intersectsLine GH :=
    triangleMidsegment_parallel_base D C A G H CD AC DA GH
      ⟨hDCA, hGH, hDGC, hDHA⟩

  have hFG_BD : ¬ BD.intersectsLine FG :=
    triangleMidsegment_parallel_base C B D F G BC BD CD FG
      ⟨hCBD, hFG, hCFB, hCGD⟩

  have hHE_BD : ¬ BD.intersectsLine HE :=
    triangleMidsegment_parallel_base A D B H E DA BD AB HE
      ⟨hADB, hHE, hAHD, hAEB⟩

  exact ⟨hEF_AC, hGH_AC, hFG_BD, hHE_BD⟩

end LeanGeo
