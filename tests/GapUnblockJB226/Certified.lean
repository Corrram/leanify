import GapUnblockJB226.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB226.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB226 "article.tex" using GapUnblockJB226.Proofs
