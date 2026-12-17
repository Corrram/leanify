import GapUnblockJB38.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB38.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB38 "article.tex" using GapUnblockJB38.Proofs
