import GapMulticoforkLegReconstruction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMulticoforkLegReconstruction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMulticoforkLegReconstruction "article.tex" using GapMulticoforkLegReconstruction.Proofs
