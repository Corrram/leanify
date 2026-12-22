import GapUnblockJB781.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB781.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB781 "article.tex" using GapUnblockJB781.Proofs
