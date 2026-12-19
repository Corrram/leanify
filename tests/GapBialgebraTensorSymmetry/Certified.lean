import GapBialgebraTensorSymmetry.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBialgebraTensorSymmetry.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBialgebraTensorSymmetry "article.tex" using GapBialgebraTensorSymmetry.Proofs
