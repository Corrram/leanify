import GapUnblockJB280.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB280.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB280 "article.tex" using GapUnblockJB280.Proofs
