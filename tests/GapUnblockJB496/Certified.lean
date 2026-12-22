import GapUnblockJB496.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB496.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB496 "article.tex" using GapUnblockJB496.Proofs
