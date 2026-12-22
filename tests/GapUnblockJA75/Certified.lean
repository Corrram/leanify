import GapUnblockJA75.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA75.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA75 "article.tex" using GapUnblockJA75.Proofs
