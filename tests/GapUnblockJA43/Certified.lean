import GapUnblockJA43.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA43.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA43 "article.tex" using GapUnblockJA43.Proofs
