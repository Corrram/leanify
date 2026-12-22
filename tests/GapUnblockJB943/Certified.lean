import GapUnblockJB943.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB943.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB943 "article.tex" using GapUnblockJB943.Proofs
