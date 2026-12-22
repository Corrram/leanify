import GapAssociateIdealClasses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAssociateIdealClasses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAssociateIdealClasses "article.tex" using GapAssociateIdealClasses.Proofs
