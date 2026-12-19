import GapUnblockJB572.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB572.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB572 "article.tex" using GapUnblockJB572.Proofs
