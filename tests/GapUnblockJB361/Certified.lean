import GapUnblockJB361.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB361.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB361 "article.tex" using GapUnblockJB361.Proofs
