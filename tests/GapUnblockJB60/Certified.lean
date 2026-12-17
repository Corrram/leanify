import GapUnblockJB60.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB60.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB60 "article.tex" using GapUnblockJB60.Proofs
