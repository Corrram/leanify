import GapUnblockJB187.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB187.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB187 "article.tex" using GapUnblockJB187.Proofs
