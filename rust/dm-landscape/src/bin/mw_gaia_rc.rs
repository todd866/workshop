fn main() {
    let rep = dm_landscape::mw_gaia_rc::run_mw_gaia_rc();
    print!("{}", dm_landscape::mw_gaia_rc::format_summary(&rep));
    if let Some(p) = std::env::args().nth(1) {
        dm_landscape::mw_gaia_rc::write_plot_json(std::path::Path::new(&p))
            .expect("write plot json");
        eprintln!("Wrote plot JSON to {p}");
    }
}
