import GapUnblockJB520.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB520.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB520 "article.tex" using GapUnblockJB520.Proofs
