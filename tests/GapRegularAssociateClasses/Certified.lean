import GapRegularAssociateClasses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRegularAssociateClasses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRegularAssociateClasses "article.tex" using GapRegularAssociateClasses.Proofs
