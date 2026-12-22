import GapUnblockJB812.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB812.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB812 "article.tex" using GapUnblockJB812.Proofs
