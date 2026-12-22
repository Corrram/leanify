import GapUnblockJB287.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB287.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB287 "article.tex" using GapUnblockJB287.Proofs
