import GapUnblockJB164.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB164.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB164 "article.tex" using GapUnblockJB164.Proofs
