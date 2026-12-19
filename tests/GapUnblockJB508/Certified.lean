import GapUnblockJB508.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB508.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB508 "article.tex" using GapUnblockJB508.Proofs
