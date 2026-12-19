import GapUnblockJB575.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB575.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB575 "article.tex" using GapUnblockJB575.Proofs
