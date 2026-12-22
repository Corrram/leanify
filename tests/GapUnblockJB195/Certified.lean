import GapUnblockJB195.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB195.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB195 "article.tex" using GapUnblockJB195.Proofs
