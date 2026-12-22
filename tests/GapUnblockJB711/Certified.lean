import GapUnblockJB711.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB711.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB711 "article.tex" using GapUnblockJB711.Proofs
