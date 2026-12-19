import GapUnblockJB378.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB378.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB378 "article.tex" using GapUnblockJB378.Proofs
