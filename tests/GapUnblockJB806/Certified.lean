import GapUnblockJB806.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB806.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB806 "article.tex" using GapUnblockJB806.Proofs
