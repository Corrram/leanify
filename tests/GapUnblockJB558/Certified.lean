import GapUnblockJB558.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB558.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB558 "article.tex" using GapUnblockJB558.Proofs
